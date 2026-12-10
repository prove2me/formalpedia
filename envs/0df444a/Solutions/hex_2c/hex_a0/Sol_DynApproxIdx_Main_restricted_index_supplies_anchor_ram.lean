-- Prove2me | solution 1 for DynApproxIdx.Main.restricted_index_supplies_anchor_ram
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:51:17.962501+00:00
-- url     : https://prove2.me/submissions/f7264ace-4bea-4b20-aa62-68cda422e78c

import Definitions.hex_cb.hex_8c.Def_DynApproxIdx_Main_RestrictedToAnchorRAM
import Definitions.hex_d9.hex_05.Def_DynApproxIdx_Main_ExactFallbackTrace
import Theorems.hex_02.hex_c5.Thm_DynApproxIdx_Main_sparse_block_recovery
open DynBrooks DynApproxIdx.Main ExactFallbackTrace

private theorem occurBound (k : ℕ) (P T : List ℕ) (κ : QKind) (i : ℕ) : i∈queryPositions k P T κ → i  ≤  T.length := by
  cases κ
  · intro h;have hi : i+P.length ≤ T.length := h.1;omega
  · intro h;have hi : i+P.length ≤ T.length := h.1;omega
  · exact fun h=>h.1
  · exact fun h=>h.1

private theorem recordAt (n : ℕ) (A : Finset ℕ) (r : SplitRecord) (h : r∈(trace n A).records) :
    ∃ i∈A,r=(0,0,i) := by
  obtain ⟨i,hi,e⟩:=Finset.mem_image.mp h
  exact ⟨i,hi,e.symm⟩

private theorem whole (m : ℕ) (A : Finset ℕ) : (trace m A).seeds=A := by
  ext i
  constructor
  · intro hi
    obtain ⟨r,rr,hit⟩:=Finset.mem_biUnion.mp hi
    obtain ⟨a,ma,rfl⟩:=recordAt m A r rr
    have e : i=a := Finset.mem_singleton.mp hit
    rwa [e]
  · intro hi
    exact Finset.mem_biUnion.mpr ⟨(0,0,i),Finset.mem_image.mpr ⟨i,hi,rfl⟩,Finset.mem_singleton_self _⟩

private theorem geometry (k m : ℕ) (A : Finset ℕ) : AnchorGeometry k A (trace m A) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro r hr;obtain ⟨i,_,rfl⟩:=recordAt m A r hr;change 0 < 1;decide
  · intro r hr;obtain ⟨i,_,rfl⟩:=recordAt m A r hr;change 0 < 1;decide
  · intro r hr;obtain ⟨i,hi,rfl⟩:=recordAt m A r hr;exact hi
  · intro r _;change r.2.2+0 ≤ r.2.2+k;omega
  · intro r _;change r.2.2 ≤ r.2.2+0+k;omega
  · intro r _;change ({r.2.2}:Finset ℕ).card ≤ 4*k+1;simp

private theorem recovery (t m : ℕ) (A : Finset ℕ) (mp : 0 < m) (end_ : ∀a∈A,a ≤ t) :
    RecoveryGeometry t m A (trace m A).seeds (trace m A).raw := by
  rw [whole]
  refine ⟨mp,end_,fun _ h=>h,fun _ h=>.inl h,?_,?_,?_⟩
  · intro i j h;exact (Finset.mem_filter.mp h).1
  · intro i j h
    have eq : j/m=i := (Finset.mem_filter.mp h).2
    omega
  · intro i h;exact Finset.mem_filter.mpr ⟨h,rfl⟩

private theorem transcript (k : ℕ) (P T : List ℕ) (κ : QKind) (mp : 0 < P.length) :
    ∃ (A : Finset ℕ),let τ:=trace P.length A; (A : Set ℕ)=queryPositions k P T κ ∧ AnchorGeometry k A τ ∧
      RecoveryGeometry T.length P.length A τ.seeds τ.raw ∧ ∀out,AnswerOK k P T out κ → TraceOutput T.length P.length κ τ out := by
  classical
  let A := (Finset.range (T.length+1)).filter (fun a=>a∈queryPositions k P T κ)
  let τ := trace P.length A
  have same (i : ℕ) : i∈A ↔ i∈queryPositions k P T κ := by
    simp only [A,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h=>⟨by have a:=occurBound k P T κ i h;omega,h⟩⟩
  have bounded : ∀i∈A,i  ≤  T.length := fun i hi=>occurBound k P T κ i ((same i).mp hi)
  have geom := recovery T.length P.length A mp bounded
  obtain ⟨unique,complete,_,_⟩:=sparse_block_recovery T.length P.length A τ.seeds τ.raw geom
  refine ⟨A,Set.ext same,geometry _ _ _,geom,?_⟩
  intro out ans
  have all (uniqueOut : out.Nodup) (valid : ∀i,i∈out ↔ i∈queryPositions k P T κ) : out.Perm (recoveryOutput T.length P.length τ.seeds τ.raw) :=
    (List.perm_ext_iff_of_nodup uniqueOut unique).mpr (fun i=>(valid i).trans ((same i).symm.trans (complete i).symm))
  have one (pick : (out=[] ∧ queryPositions k P T κ=∅) ∨ ∃i∈queryPositions k P T κ,out=[i]) :
      (out=[] ∧ τ.seeds=∅) ∨ ∃i∈τ.seeds,out=[i] := by
    change (out=[] ∧ (trace P.length A).seeds=∅) ∨ ∃i∈(trace P.length A).seeds,out=[i]
    rw [whole]
    rcases pick with ⟨eq,empty⟩|⟨i,hi,eq⟩
    · refine .inl ⟨eq,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro j hj
      have x := (same j).mp hj
      rw [empty] at x
      exact x
    · exact .inr ⟨i,(same i).mpr hi,eq⟩
  cases κ
  · exact one ans
  · exact all ans.1 ans.2
  · exact one ans
  · exact all ans.1 ans.2


private theorem monotoneBounds {R : DynBrooks.Program} {w : ℕ} {ω : ℕ→BitVec w} {inputs : List ℕ}
    {ops : List (List ℕ)} {i : ℕ} {oldT oldS newT newS : ℝ}
    (h : WithinBounds R ω inputs ops i oldT oldS) (ht : oldT ≤ newT) (hs : oldS ≤ newS) :
    WithinBounds R ω inputs ops i newT newS := by
  obtain ⟨a,atStart,⟨j,st,tb⟩,space⟩:=h
  exact ⟨a,atStart,⟨j,st,tb.trans ht⟩,fun p time=>by obtain ⟨n,occ,b⟩:=space p time;exact ⟨n,occ,b.trans hs⟩⟩

private theorem fanoutBound (k m : ℕ) (A : Finset ℕ) (L : ℝ) (one : 1 ≤ L) (lim : (k : ℝ) ≤ L) :
    ((trace m A).fanout k : ℝ) ≤ 23*L^2 := by
  have two : (2*(k : ℝ)+1) ≤ 3*L := by linarith
  have four : (4*(k : ℝ)+2) ≤ 6*L := by linarith
  have work := mul_le_mul two four (by positivity) (show 0 ≤ 3*L by positivity)
  have last : (5 : ℝ) ≤ 5*L^2 := by nlinarith
  change (((1*1*(2*k+1)*(4*k+2)+5 : ℕ) : ℝ)) ≤ _
  push_cast
  norm_num
  nlinarith

private theorem traceWork (t m : ℕ) (A : Finset ℕ) : A.card ≤ (trace m A).work t m := by
  have rows : (trace m A).records.card=A.card := by
    change (A.image (fun i=>(0,0,i))).card=A.card
    apply Finset.card_image_of_injective
    intro i j eq
    exact congrArg (fun r : SplitRecord=>r.2.2) eq
  unfold AnchorTrace.work
  omega

private theorem exactCharge {k : ℕ} {σ : List Op} {i : ℕ} {κ : QKind} {P : List ℕ} {A : Finset ℕ}
    (atQuery : σ[i]?=some (.qry κ P)) (same : (A : Set ℕ)=queryPositions k P (textAt σ i) κ) :
    queryCharge k σ i = (P.length : ℝ) + if reportingKind κ then hitMultiplier k κ*A.card else 0 := by
  unfold queryCharge
  rw [atQuery]
  cases κ
  · simp [reportingKind]
  · have eq : OccH k P (textAt σ i) = (A : Set ℕ) := same.symm
    change (P.length : ℝ) + ((OccH k P (textAt σ i)).ncard : ℝ) = _
    rw [eq]
    simp [reportingKind,hitMultiplier]
  · simp [reportingKind]
  · have eq : PMEdits.Main.Occ k P (textAt σ i) = (A : Set ℕ) := same.symm
    change (P.length : ℝ) + 3^k*((PMEdits.Main.Occ k P (textAt σ i)).ncard : ℝ) = _
    rw [eq]
    simp [reportingKind,hitMultiplier]

theorem solution : RestrictedToAnchorRAM.Spec := by
  intro c e b R K d cBig idx
  obtain ⟨Kpos,run⟩:=idx
  refine ⟨by positivity,?_⟩
  intro k kpos s σ valid w width
  let L:=Real.logb 2 s
  let F:=c^k*L^k/(Nat.factorial k:ℝ)
  let S:=K*(s:ℝ)*F*L^e
  let S' := (23*K)*(s:ℝ)*F*L^(e+2)
  let ops:=σ.map Op.words
  let costs : ℕ→ℝ := fun j=>match j with
    | 0 => K*(s:ℝ)
    | i+1 => K*(F+queryCharge k σ i)*L^e
  let good : Set (ℕ→BitVec w) := {ω | ∀ j ≤ σ.length,WithinBounds R ω [k,s] ops j (costs j) S}
  obtain ⟨answer,finish,space,measure⟩:=run k kpos s σ valid w width
  have sCast : (2 : ℝ)^k ≤ (s : ℝ) := by exact_mod_cast valid.2.1
  have sPos : 0 < (s : ℝ) := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^k) sCast
  have kL : (k : ℝ) ≤ L := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) sPos).2
    simpa [Real.rpow_natCast] using sCast
  have one : 1 ≤ L := (by exact_mod_cast kpos : (1 : ℝ) ≤ k).trans kL
  have lp : 0 ≤ L := by linarith
  have fp : 0 ≤ F := by dsimp [F];positivity
  have Lpow : L^e ≤ L^(e+2) := pow_le_pow_right₀ one (by omega)
  have Kscale : K ≤ 23*K := by linarith
  have Kbound : K*L^e ≤ 23*K*L^(e+2) := mul_le_mul Kscale Lpow (by positivity) (by positivity)
  have scaleSpace : S ≤ S' := by
    calc
      S = (K*L^e)*((s:ℝ)*F) := by dsimp [S];ring
      _ ≤ ((23*K)*L^(e+2))*((s:ℝ)*F) := mul_le_mul_of_nonneg_right Kbound (by positivity)
      _ = S' := by dsimp [S'];ring
  have charge (a : ℝ) (nonneg : 0 ≤ a) : K*a*L^e ≤ 23*K*a*L^(e+2) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right Kbound nonneg
  have countNonneg (i : ℕ) : 0 ≤ queryCharge k σ i := by
    unfold queryCharge
    split
    · rename_i κ P query
      cases κ <;> positivity
    · exact le_rfl
  change ∃ good : Set (ℕ→BitVec w),_
  refine ⟨good,measure,finish,?_,?_,?_⟩
  · intro ω j jOk state ss t tb
    obtain ⟨n,occupancy,bound⟩:=space ω j jOk state ss t tb
    exact ⟨n,occupancy,bound.trans scaleSpace⟩
  · intro ω ok
    exact monotoneBounds (ok 0 (Nat.zero_le _)) (mul_le_mul_of_nonneg_right Kscale (by positivity)) scaleSpace
  · intro ω i live
    have step : i+1 ≤ σ.length := by omega
    cases atI : σ[i]? with
    | none =>
      intro ok
      have base := ok (i+1) step
      have zero : queryCharge k σ i=0 := by simp [queryCharge,atI]
      exact monotoneBounds base (by simpa [costs,zero] using charge F fp) scaleSpace
    | some op =>
      cases op with
      | ins p x =>
        intro ok
        have base := ok (i+1) step
        have zero : queryCharge k σ i=0 := by simp [queryCharge,atI]
        exact monotoneBounds base (by simpa [costs,zero] using charge F fp) scaleSpace
      | del p =>
        intro ok
        have base := ok (i+1) step
        have zero : queryCharge k σ i=0 := by simp [queryCharge,atI]
        exact monotoneBounds base (by simpa [costs,zero] using charge F fp) scaleSpace
      | qry κ P =>
        change (if k < P.length ∧ P.length ≤ (textAt σ i).length then
          HardAnchorRun R ω k s σ i κ P (ω∈good) (23*K) F (L^(e+2)) S'
          else (∀out,opOutput R ω [k,s] ops (i+1)=some out → AnswerOK k P (textAt σ i) out κ) ∧
            (ω∈good → WithinBounds R ω [k,s] ops (i+1) (23*K*(F+queryCharge k σ i)*L^(e+2)) S'))
        by_cases hard : k < P.length ∧ P.length ≤ (textAt σ i).length
        · rw [if_pos hard]
          have mp : 0 < P.length := by have := hard.1;omega
          obtain ⟨A,same,geom,recover,exactAnswer⟩:=transcript k P (textAt σ i) κ mp
          refine ⟨A,trace P.length A,same,geom,recover,fun out h=>exactAnswer out (answer ω i κ P out atI h),?_⟩
          intro ok
          let unit := K*hitMultiplier k κ*L^e
          have hit : 0 ≤ hitMultiplier k κ := by cases κ <;> simp [hitMultiplier]
          have up : 0 ≤ unit := by dsimp [unit];positivity
          have fan := fanoutBound k P.length A L one kL
          have fee : unit*((trace P.length A).fanout k:ℝ) ≤ 23*K*hitMultiplier k κ*L^(e+2) := by
            calc
              _ ≤ unit*(23*L^2) := mul_le_mul_of_nonneg_left fan up
              _ = _ := by dsimp [unit];rw [pow_add];ring
          have records : (A.card : ℝ) ≤ ((trace P.length A).work (textAt σ i).length P.length : ℝ) := by
            exact_mod_cast traceWork (textAt σ i).length P.length A
          have more := mul_le_mul_of_nonneg_left records up
          refine ⟨unit,up,fee,monotoneBounds (ok (i+1) step) ?_ scaleSpace⟩
          have factor := charge (F+P.length) (by positivity)
          change K*(F+queryCharge k σ i)*L^e ≤ _
          rw [exactCharge atI same]
          by_cases rep : reportingKind κ
          · simp only [if_pos rep]
            calc
              _ = K*(F+P.length)*L^e+unit*A.card := by dsimp [unit];ring
              _ ≤ _ := add_le_add factor more
          · simpa [rep] using factor
        · rw [if_neg hard]
          refine ⟨fun out h=>answer ω i κ P out atI h,?_⟩
          intro ok
          exact monotoneBounds (ok (i+1) step) (charge _ (add_nonneg fp (countNonneg i))) scaleSpace
