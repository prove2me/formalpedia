-- Prove2me | solution 1 for P12ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:20:29.491831+00:00
-- url     : https://prove2.me/submissions/ace01869-4885-4a56-a34f-8e2b62d9a6b3

module
public import Definitions.hex_d7.hex_dc.Def_P12AResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace Polar
open Finset Module Classical
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
private theorem parity (x : F) : x+x = 0 := (show ∀ a : ZMod 2, a+a=0 by decide) _
private theorem sym {B : Form V} (h : Alt B) (x y) : B x y = B y x := by
  have eq := h (x+y)
  simp only [map_add,LinearMap.add_apply,h x,h y,zero_add,add_zero] at eq
  exact add_left_cancel (eq.trans (parity (B y x)).symm)
private theorem extendIso {B : Form V} (alt : Alt B) {L : Submodule F V} (l : Iso B L)
    {x : V} (ok : ∀ w ∈ L, B w x=0) : Iso B (L ⊔ Submodule.span F {x}) := by
  intro u hu v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hd
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,l a ha c hc,ok a ha,
    sym alt x c,ok c hc,alt x,smul_zero,zero_add]
namespace System
variable (Q : System V W) [Module.Finite F W]
private theorem maximal [Module.Finite F V] (t : Q.Tags) : ∃ L, Q.Adapted t L := by
  have grow : ∀ h (L : Submodule F V), finrank F Q.T ≤ finrank F L+h → L≤Q.T → Iso (Q.form t) L →
      ∃ H, Q.Adapted t H := by
    intro h;induction h with
    | zero =>
      intro L rank s l
      have eq := Submodule.eq_of_le_of_finrank_eq s (le_antisymm (Submodule.finrank_mono s) rank)
      exact ⟨L,s,l,fun x hx _ => eq.symm ▸ hx⟩
    | succ h ih =>
      intro L rank s l
      by_cases m : ∀ x ∈ Q.T, (∀ w ∈ L, Q.form t w x=0) → x∈L
      · exact ⟨L,s,l,m⟩
      · push Not at m;obtain ⟨x,hx,p,no⟩ := m
        apply ih (L ⊔ Submodule.span F {x})
        · rw [Submodule.finrank_sup_span_singleton no];omega
        · exact sup_le s (Submodule.span_le.mpr (by rintro _ rfl;exact hx))
        · exact extendIso (fun v => by simp [form,Q.alt]) l p
  exact grow (finrank F Q.T) ⊥ (by simp) bot_le (by simp [Iso])

private theorem retraction (x : Q.P) : Q.retract x.val = x :=
  DFunLike.congr_fun (Classical.choose_spec (LinearMap.exists_extend (LinearMap.id : Q.P →ₗ[F] Q.P))) x
private theorem signAdd (a b : F) : sign (a+b) = sign a * sign b := by
  have h : ∀ a b : ZMod 2, sign (a+b) = sign a * sign b := by decide
  exact h a b
private theorem signNZ (x : F) (h : x≠0) : sign x = -1 := if_neg h
private theorem orth (x : W) (hx : x∈Q.P) :
    (∑ t : Q.Tags, sign (Q.character t x)) = if x=0 then (2:ℤ)^Q.d else 0 := by
  by_cases z : x=0
  · subst x;simp [sign,Tags,F,ZMod.card]
  rw [if_neg z]
  have nx : Q.retract x ≠ 0 := by
    have e := Q.retraction ⟨x,hx⟩;dsimp only at e;rw [e];exact fun v => z (congrArg Subtype.val v)
  obtain ⟨f,hf⟩ : ∃ f : Dual F Q.P, f (Q.retract x) ≠ 0 := by
    by_contra! k;exact nx ((Module.forall_dual_apply_eq_zero_iff F _).mp k)
  obtain ⟨u,rfl⟩ := ((finBasis F Q.P).constr F (M':=F)).surjective f
  have k : Q.character u x ≠ 0 := hf
  let a := fun t : Q.Tags => sign (Q.character t x)
  have cancel : ∑ t, a t = ∑ t, -a t := by
    apply Fintype.sum_equiv (Equiv.addRight (-u))
    intro t;change a t = -a (t + -u)
    have e : t=(t + -u)+u := by simp
    unfold a;conv_lhs => rw [e]
    have d : Q.character (t + -u + u) x = Q.character (t + -u) x + Q.character u x := by
      unfold character;rw [map_add];rfl
    rw [d,signAdd,signNZ _ k,mul_neg_one];
  rw [sum_neg_distrib] at cancel
  change ∑ t, a t = 0;omega
private def piece (t : Q.Tags) (x : V) : ℤ := if Q.q x ∈ Q.P then sign (Q.character t (Q.q x)) else 0

private theorem cross (t : Q.Tags) (x w : V) :
    Q.character t (Q.q (w+x)) = Q.character t (Q.q x) +
      (Q.character t (Q.q w - Q.q 0) + Q.form t w x) := by
  rw [Q.add];simp only [form,LinearMap.compr₂_apply,map_add,map_sub];abel
private theorem slice (x w : V) (h : w ∈ Q.T) : Q.q (w+x) ∈ Q.P ↔ Q.q x ∈ Q.P := by
  have e : Q.P.mkQ (Q.q w - Q.q 0)=0 := h
  have z : Q.P.mkQ (Q.B w x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨(w,x),rfl⟩)
  have eq : Q.P.mkQ (Q.q (w+x)) = Q.P.mkQ (Q.q x) := by
    rw [Q.add,show Q.q w+Q.q x-Q.q 0+Q.B w x = Q.q w-Q.q 0 + Q.q x + Q.B w x by abel]
    rw [map_add,map_add,e,z,zero_add,add_zero]
  exact ((Submodule.Quotient.mk_eq_zero Q.P).symm.trans ((congrArg (· = 0) eq).to_iff)).trans
    (Submodule.Quotient.mk_eq_zero _)
private theorem oneCoset (t : Q.Tags) (L : Submodule F V) (ad : Q.Adapted t L) (x : V) (hx : Q.Good t L x) :
    ∀ y, Q.Good t L y ↔ y-x ∈ L := by
  intro y;constructor
  · intro h
    apply ad.2.2
    · rw [T,LinearMap.mem_ker,map_sub,sub_eq_zero]
      change Q.P.mkQ (Q.q y-Q.q 0) = Q.P.mkQ (Q.q x-Q.q 0)
      have a : Q.P.mkQ (Q.q y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h.1
      have b : Q.P.mkQ (Q.q x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx.1
      rw [map_sub,map_sub,a,b]
    · intro w hw;rw [map_sub,sub_eq_zero];exact add_left_cancel ((h.2 w hw).trans (hx.2 w hw).symm)
  · intro h;have e : y = (y-x)+x := (sub_add_cancel _ _).symm
    rw [e];refine ⟨(Q.slice x _ (ad.1 h)).mpr hx.1,?_⟩
    intro w hw;rw [map_add,ad.2.1 w hw _ h,zero_add];exact hx.2 w hw
private theorem cancelInside [Fintype V] (t : Q.Tags) (L : Submodule F V) (ad : Q.Adapted t L) :
    (∑ x, Q.piece t x) = ∑ x, if Q.Good t L x then Q.piece t x else 0 := by
  haveI : Fintype L := Fintype.ofFinite _
  let M : ℤ := Fintype.card L
  have nonzero : M ≠ 0 := Int.ofNat_ne_zero.mpr Fintype.card_ne_zero
  have inner (x : V) : (∑ w : L, Q.piece t (w.val+x)) = M * (if Q.Good t L x then Q.piece t x else 0) := by
    by_cases a : Q.q x ∈ Q.P
    · by_cases g : Q.Good t L x
      · rw [if_pos g]
        have same (w : L) : Q.piece t (w.val+x) = Q.piece t x := by
          unfold piece;rw [if_pos ((Q.slice x _ (ad.1 w.property)).mpr a),if_pos a,Q.cross,g.2 _ w.property,add_zero]
        simp [same,M]
      · rw [if_neg g,mul_zero];unfold Good at g;push Not at g
        obtain ⟨u,hu,ne⟩ := g a
        let v : L := ⟨u,hu⟩
        let J := fun w : L => Q.piece t (w.val+x)
        have flip (w : L) : J (w+v) = -J w := by
          change Q.piece t (w.val+u+x) = -Q.piece t (w.val+x)
          rw [add_comm w.val u,add_assoc];unfold piece
          rw [if_pos ((Q.slice _ _ (ad.1 hu)).mpr ((Q.slice x _ (ad.1 w.property)).mpr a)),
              if_pos ((Q.slice x _ (ad.1 w.property)).mpr a),Q.cross t _ u,map_add (Q.form t u),
              ad.2.1 _ hu _ w.property,zero_add,signAdd,signNZ _ ne,mul_neg_one]
        have z : (∑ w, J w) = ∑ w, -J w := by
          rw [←Equiv.sum_comp (Equiv.addRight v) J];exact sum_congr rfl (fun w _ => flip w)
        rw [sum_neg_distrib] at z;change ∑ w, J w=0;omega
    · rw [if_neg (fun h => a h.1),mul_zero]
      exact sum_eq_zero (fun w _ => if_neg (fun h => a ((Q.slice _ _ (ad.1 w.property)).mp h)))
  apply mul_left_cancel₀ nonzero
  calc
    _ = ∑ _w : L, ∑ x, Q.piece t x := by simp [M]
    _ = ∑ w : L, ∑ x, Q.piece t (w.val+x) := by
      apply sum_congr rfl;intro w _;exact (Equiv.sum_comp (Equiv.addLeft w.val) _).symm
    _ = _ := by rw [sum_comm];simp_rw [inner];rw [mul_sum]
private theorem gauss [Fintype V] (t : Q.Tags) (L : Submodule F V) (ad : Q.Adapted t L) :
    Q.solve t L = ∑ x, Q.piece t x := by
  rw [Q.cancelInside t L ad];unfold solve;split
  · next h =>
      let x := h.choose
      have g := h.choose_spec
      haveI : Fintype L := Fintype.ofFinite _
      rw [←sum_filter]
      have count : Fintype.card L = 2^finrank F L := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
      calc
        _ = ∑ _w : L, sign (Q.character t (Q.q x)) := by simp [count,x]
        _ = _ := by
          refine sum_bij (fun w _ => w.val+x) ?_ ?_ ?_ ?_
          · intro w _;refine mem_filter.mpr ⟨mem_univ _,(Q.oneCoset t L ad x g _).mpr ?_⟩;simpa using w.property
          · intro a _ b _ e;exact Subtype.ext (add_right_cancel e)
          · intro y hy;exact ⟨⟨y-x,(Q.oneCoset t L ad x g y).mp (mem_filter.mp hy).2⟩,mem_univ _,sub_add_cancel _ _⟩
          · intro w _;unfold piece
            rw [if_pos ((Q.slice x _ (ad.1 w.property)).mpr g.1),Q.cross,g.2 _ w.property,add_zero]
  · next no => push Not at no;simp [no]
private theorem counting : Counting := by
  intro V W _ _ _ _ _ _ Q
  refine ⟨by simp [Tags,F,ZMod.card],Q.maximal,?_⟩
  intro L ok
  simp_rw [fun t => Q.gauss t _ (ok t)];rw [sum_comm]
  have every (x : V) : (∑ t, Q.piece t x) = if Q.q x=0 then (2:ℤ)^Q.d else 0 := by
    by_cases h : Q.q x ∈ Q.P
    · simp only [piece,if_pos h];exact Q.orth _ h
    · have nz : Q.q x≠0 := fun e => h (by rw [e];exact Submodule.zero_mem _)
      simp [piece,h,nz]
  simp_rw [every];rw [←sum_filter,sum_const,solutions,Nat.card_eq_fintype_card,Fintype.card_subtype,nsmul_eq_mul,mul_comm]
end System

variable [Module.Finite F V]
private theorem enlarge {B : Form V} (h : Alt B) {X Y : Submodule F V} (hx : Iso B X) (hy : Iso B Y)
    (sep : ∀ x ∈ X, ∀ y ∈ Y, B x y = 0) : Iso B (X ⊔ Y) := by
  intro a ha b hb
  obtain ⟨x,hx',y,hy',rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hb
  simp only [map_add,LinearMap.add_apply,hx _ hx' _ hu,hy _ hy' _ hv,sep _ hx' _ hv,sym h y u,
    sep _ hu _ hy',zero_add]
private theorem cyclic (B C : Form V) (a : Alt B) (b : Alt C) (f : V → V)
    (move : ∀ x y, B (f x) y = C x y) (u : V) :
    ∃ X : Submodule F V, u∈X ∧ Iso B X ∧ B.orthogonal X ≤ C.orthogonal X := by
  let v := fun k : ℕ => f^[k] u
  let X := Submodule.span F (Set.range v)
  have nxt (i) : v (i+1) = f (v i) := Function.iterate_succ_apply' _ _ _
  have base : ∀ i j : ℕ, i ≤ j → B (v i) (v j)=0 := by
    suffices gap : ∀ t : ℕ, ∀ i : ℕ, B (v i) (v (i+t))=0 by
      intro i j hij;obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hij;exact gap _ _
    intro t;induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i;match t with
      | 0 => exact a _
      | 1 => rw [nxt,sym a,move];exact b _
      | t+2 =>
        rw [show i+(t+2) = ((i+1)+t)+1 by omega,nxt,sym a,move,sym b,←move,←nxt]
        exact ih t (by omega) (i+1)
  have pair (i j) : B (v i) (v j)=0 := by
    rcases le_total i j with e|e
    · exact base _ _ e
    · rw [sym a];exact base _ _ e
  have spanarg {P : Form V} {y : V} (m : ∀ i, P (v i) y=0) : ∀ w ∈ X, P w y=0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x h => obtain ⟨i,rfl⟩ := h;exact m i
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul r x _ hx => simp [hx]
  refine ⟨X,Submodule.subset_span ⟨0,rfl⟩,?_,?_⟩
  · intro w hw y hy
    exact spanarg (P:=B) (y:=y) (fun i => (sym a _ _).trans (spanarg (P:=B) (fun j => pair j i) _ hy)) w hw
  · intro y hy
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    apply spanarg;intro i;rw [←move,←nxt]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hy _ (Submodule.subset_span ⟨i+1,rfl⟩)

private theorem peel (B C : Form V) (a : Alt B) (b : Alt C) (pos : 0<finrank F V) :
    ∃ X Y : Submodule F V, 0<finrank F X ∧ Disjoint X Y ∧
      finrank F V ≤ 2*finrank F X + finrank F Y ∧ Iso B X ∧ Iso C X ∧
      Y ≤ B.orthogonal X ∧ Y ≤ C.orthogonal X := by
  have seed : ∃ X H : Submodule F V, X≠⊥ ∧ X≤H ∧ H≤B.orthogonal X ∧ H≤C.orthogonal X ∧
      finrank F V ≤ finrank F X + finrank F H := by
    by_cases non : B.ker=⊥
    · have sur : Function.Surjective B :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
          (LinearMap.ker_eq_bot.mp non)
      choose f hf using fun x => sur (C x)
      haveI : Nontrivial V := Module.finrank_pos_iff.mp pos
      obtain ⟨u,hu⟩ := exists_ne (0:V)
      obtain ⟨X,hx,iso,e⟩ := cyclic B C a b f (fun x y => DFunLike.congr_fun (hf x) y) u
      refine ⟨X,B.orthogonal X,(Submodule.ne_bot_iff _).mpr ⟨u,hx,hu⟩,?_,le_rfl,e,?_⟩
      · intro x h;exact LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun y hy => iso y hy x h)
      · rw [LinearMap.BilinForm.finrank_add_finrank_orthogonal'];exact Nat.le_add_right ..
    · obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot non
      let X := Submodule.span F {x}
      have xX : x ∈ X := Submodule.subset_span (Set.mem_singleton _)
      refine ⟨X,C.orthogonal X,(Submodule.ne_bot_iff _).mpr ⟨x,xX,nz⟩,?_,?_,le_rfl,?_⟩
      · intro v hv;apply LinearMap.BilinForm.mem_orthogonal_iff.mpr;intro w hw
        obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
        obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
        simp [b x]
      · intro v _;apply LinearMap.BilinForm.mem_orthogonal_iff.mpr;intro w hw
        obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
        simp [LinearMap.mem_ker.mp hx]
      · rw [LinearMap.BilinForm.finrank_add_finrank_orthogonal'];exact Nat.le_add_right ..
  obtain ⟨X,H,nz,m,l,r,cost⟩ := seed
  obtain ⟨K,h⟩ := X.exists_isCompl
  let Y := K ⊓ H
  have dis : Disjoint X Y := h.disjoint.mono_right inf_le_left
  have eq : X ⊔ Y = H := by rw [show Y=K ⊓ H from rfl,←sup_inf_assoc_of_le K m,h.sup_eq_top,top_inf_eq]
  have rk := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [dis.eq_bot,finrank_bot,add_zero,eq] at rk
  have lower := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nz)
  rw [finrank_bot] at lower
  exact ⟨X,Y,lower,dis,by omega,(fun x hx y hy => LinearMap.BilinForm.mem_orthogonal_iff.mp (l (m hy)) x hx),
    (fun x hx y hy => LinearMap.BilinForm.mem_orthogonal_iff.mp (r (m hy)) x hx),
    le_trans inf_le_right l,le_trans inf_le_right r⟩

private theorem common : ∀ k (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V],
    finrank F V=k → ∀ (B C : Form V), Alt B → Alt C →
    ∃ L : Submodule F V, Iso B L ∧ Iso C L ∧ finrank F V ≤ 2*finrank F L := by
  intro k;induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ _ e B C a b
    by_cases zero : k=0
    · exact ⟨⊥,by simp [Iso],by simp [Iso],by omega⟩
    obtain ⟨X,Y,p,dis,rank,s,t,l,r⟩ := peel B C a b (by omega)
    have d := Submodule.finrank_sup_add_finrank_inf_eq X Y
    rw [dis.eq_bot,finrank_bot,add_zero] at d
    have up := (X⊔Y : Submodule F V).finrank_le
    obtain ⟨Z,u,v,z⟩ := ih (finrank F Y) (by omega) Y rfl (B.restrict Y) (C.restrict Y)
      (fun x => a x.val) (fun x => b x.val)
    let W := Z.map Y.subtype
    have sub : W≤Y := Submodule.map_subtype_le _ _
    have eq : finrank F W = finrank F Z := Submodule.finrank_map_subtype_eq _ _
    refine ⟨X⊔W,enlarge a s ?_ ?_,enlarge b t ?_ ?_,?_⟩
    · rintro _ ⟨w,hw,rfl⟩ _ ⟨y,hy,rfl⟩;exact u w hw y hy
    · intro x hx y hy;exact LinearMap.BilinForm.mem_orthogonal_iff.mp (l (sub hy)) x hx
    · rintro _ ⟨w,hw,rfl⟩ _ ⟨y,hy,rfl⟩;exact v w hw y hy
    · intro x hx y hy;exact LinearMap.BilinForm.mem_orthogonal_iff.mp (r (sub hy)) x hx
    · have out := Submodule.finrank_sup_add_finrank_inf_eq X W
      rw [(dis.mono_right sub).eq_bot,finrank_bot] at out;omega

private def pairs (m e) : Form (Model m e) :=
  LinearMap.mk₂ F (fun x y => ∑ i, (x.1 i * y.2.1 i + x.2.1 i * y.1 i))
    (by intro x y z;simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib];ring)
    (by intro c x y;simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_sum];apply sum_congr rfl;intros;ring)
    (by intro x y z;simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,sum_add_distrib];ring)
    (by intro c x y;simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_sum];apply sum_congr rfl;intros;ring)
private theorem geometry : Geometry := by
  refine ⟨fun V _ _ _ => common _ V rfl,?_⟩
  intro m e _
  have dim : finrank F (Model m e) = 2*m+e := by simp [Model,finrank_prod];omega
  refine ⟨pairs m e,?_,dim,?_⟩
  · intro x;unfold pairs;rw [LinearMap.mk₂_apply];apply sum_eq_zero
    intro i _;rw [mul_comm,parity]
  · intro L iso
    have bound : finrank F (pairs m e).ker ≤ e := by
      let π := ((LinearMap.snd F (Fin m → F) (Fin e → F)).comp
        (LinearMap.snd F (Fin m → F) ((Fin m → F) × (Fin e → F)))).domRestrict (pairs m e).ker
      have inj : Function.Injective π := by
        apply LinearMap.ker_eq_bot.mp;apply LinearMap.ker_eq_bot'.mpr
        intro x hx;have z := LinearMap.mem_ker.mp x.property
        apply Subtype.ext;apply Prod.ext
        · funext i;have h := DFunLike.congr_fun z (0,Pi.single i 1,0)
          simpa [pairs,Pi.single_apply] using h
        · apply Prod.ext
          · funext i;have h := DFunLike.congr_fun z (Pi.single i 1,0,0)
            simpa [pairs,Pi.single_apply] using h
          · exact hx
      simpa using LinearMap.finrank_le_finrank_of_injective inj
    have le : L≤(pairs m e).orthogonal L := fun _ h =>
      LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun x hx => iso x hx _ h)
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=pairs m e) L
    have := Submodule.finrank_mono le
    have inf := Submodule.finrank_mono (show L ⊓ (pairs m e).ker ≤ (pairs m e).ker from inf_le_right)
    omega
end Polar
end

theorem solution : Polar.Counting ∧ Polar.Geometry := by
  exact ⟨Polar.System.counting,Polar.geometry⟩
