-- Prove2me | Definitions.hex_d2.hex_ca.Def_NCEntropy41
-- name    : NCEntropy41
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:25:53.20525+00:00
-- url     : https://prove2.me/theorems/d2caf81e-31e5-5b2f-aae9-d5c0172170d9
-- title:
--   Factoring the comparison into identical channel uses
-- statement:
--   The public choices factor over sites. Grouping the two rows of reports and the residual registers by site gives a product of one-use comparison channels on matrix units and hence on every input state. The dimensions and entries of the local payload measurements can be computed from the finite graph and the chosen stage.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.FinePort, Noncomputability.LocalPair, Noncomputability.BranchGroup, Noncomputability.PreparedAcross.

import Definitions.hex_d6.hex_ea.Def_NCEntropy40
import Mathlib.Data.Complex.Basic

/- Noncomputability.FinePort -/
section
/-! # Grouping the full comparison draw by port -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {m k b n Δ : ℕ} {p F : ℝ}

private theorem draw_recover (ω : BellDraw b n) : assembleDraw (trialAt ω) = ω := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)
  · ext ⟨i,j⟩
    simp [assembleDraw, trialAt, Mask.mem_portSet]
  all_goals ext i; simp [assembleDraw, trialAt]

private theorem trial_recover (x : Fin n → PortTrial b) (i : Fin n) :
    trialAt (assembleDraw x) i = x i := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)
  · ext j
    simp [trialAt, assembleDraw, Mask.mem_portSet]
  all_goals simp [trialAt, assembleDraw]

private theorem port_trial_product (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) (ω : BellDraw b n) :
    BellDraw.mass up act sw ω = ∏ i, portTrialMass p (trialAt ω i) := by
  have count : Fintype.card (Finset (Fin n × Graph.Site)) =
      Fintype.card (Finset Graph.Site) ^ n := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (Mask.portSet_bijective (Ω := Graph.Site) n)),
      Fintype.card_fun, Fintype.card_fin]
  simp only [trialAt, BellDraw.mass, assignmentMass, portTrialMass, hu, ha, hs,
    decide_eq_true_eq, prod_mul_distrib, prod_div_distrib, prod_const, card_univ,
    count, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

theorem trial_at_report (ω : BellDraw b n) (i : Fin n) :
    portTrialReport (trialAt ω i) = ((modeX ω i,modeY ω i),ω.1.2.2.2 i) := by
  have empty : Mask.portSet ω.1.1 i = ∅ ↔ ∀ j, (i,j) ∉ ω.1.1 := by
    simp only [eq_empty_iff_forall_notMem, Mask.mem_portSet]
  simp only [trialAt, portTrialReport, modeX, mask, firstMask, report, modeY, secondWidth,
    initialSecond, switches, Mask.mem_portSet, draw, assigned, mem_filter, mem_univ,
    true_and, and_true, decide_eq_true_eq, decide_eq_false_iff_not, empty]
  rfl

theorem view_assemble (e : Repair.Port m (Fin k) ≃ Fin n) (x : Fin n → FinePort b n) :
    fineView e (assembleFine e x) = x := by
  funext i
  simp only [fineView, assembleFine, Prod.mk.eta, Equiv.symm_apply_apply, trial_recover,
    Equiv.apply_symm_apply]

theorem assemble_view (e : Repair.Port m (Fin k) ≃ Fin n) (z : Keeps n × Initial m k b n) :
    assembleFine e (fineView e z) = z := by
  simp only [assembleFine, fineView, draw_recover, Equiv.symm_apply_apply,
    Prod.mk.eta, Equiv.apply_symm_apply]

theorem fine_view (e : Repair.Port m (Fin k) ≃ Fin n) (x : Fin (m+1) → FineSite b k)
    (v : Fin (m+1)) (t : Fin k) :
    fineView e (fineSitePort e x) (e (v,t)) = liftFinePort (fun j => e (v,j)) (x v t) := by
  rw [fineSitePort, view_assemble]
  unfold embedAt
  rw [e.symm_apply_apply]

theorem single_site_view (x : FineSite b k) (i : Fin k) :
    fineView (singleSiteIndex k) (singleSitePort x) i = x i := by
  have h := fine_view (singleSiteIndex k) (fun _ => x) 0 i
  change fineView (singleSiteIndex k) (singleSitePort x) i =
    liftFinePort (fun j => j) (x i) at h
  rw [h]
  simp [liftFinePort, liftDecision]

theorem lift_fine_injective (b : ℕ) (f : Fin k → Fin n) (inj : Function.Injective f) :
    Function.Injective (liftFinePort (b := b) f) := by
  have onOption : Function.Injective (Option.map f) := by
    rintro (_|j) (_|j') <;> simp [inj.eq_iff]
  rintro ⟨d,⟨a,c⟩,h⟩ ⟨d',⟨a',c'⟩,h'⟩
  simp [liftFinePort, liftDecision, onOption.eq_iff, Prod.ext_iff]

theorem fine_site_injective (b : ℕ) (e : Repair.Port m (Fin k) ≃ Fin n) :
    Function.Injective (fineSitePort (b := b) e) := by
  intro x y same
  funext v t
  have inj : Function.Injective (fun j => e (v,j)) :=
    fun _ _ h => congrArg Prod.snd (e.injective h)
  apply lift_fine_injective b _ inj
  rw [← fine_view, ← fine_view, same]

theorem fine_mass_factor (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (z : Keeps r.n × Initial m k b r.n) :
    keepMass p z.1 * initialMass r h up act sw z.2 =
      ∏ i, finePortMass p (r.markRate i) (h.rate (p^5) i) (fun j => h.rate (p^5) j i)
        (coinWeight r.V r.γ (r.e.symm i)) (fineView r.e z i) := by
  let q := fullMass r h up act sw
  have point (v : Keeps r.n × Skeleton m k b r.n) :
      q (splitFull.symm v) = keepMass p v.1 * preMass r h up act sw v.2 := by
    have eq := congrFun (split_full_law r h up act sw) v
    simpa only [q, law, ← Equiv.eq_symm_apply, Fintype.sum_ite_eq'] using eq
  have coins (c : Coins m k) :
      coinMass r.V r.γ c = ∏ i, coinWeight r.V r.γ (r.e.symm i) (c (r.e.symm i)) :=
    (r.e.symm.prod_comp (fun j => coinWeight r.V r.γ j (c j))).symm
  rw [initialMass, ← mul_assoc, ← point (z.1,z.2.1)]
  simp only [q, fullMass, detailMass, experimentMass, unpack,
    port_trial_product up act sw hu ha hs, decisionArray, extraMass,
    finePortMass, fineView, coins, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.LocalPair -/
section
/-! # The local channel depends only on the data at one port -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open Graph Layout ReferencePurity RealPauli
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n n' m m' k k' : ℕ} {C : Ports b}

theorem local_pair_exists (J : Gates C) (S : Finset Graph.Site) (R : Mask.Flag (widths b))
    (s t : Seed b n) :
    ∃ N : PairMap b, ∃ L R' : LocalMap b,
      firstOutput J.U J.Ψ J.χ S s L ∧ secondOutput J.V J.Φ R t R' ∧
      N = parallelRead L R' := by
  obtain ⟨L,hL⟩ := first_exists J.U J.Ψ J.χ S s
  obtain ⟨K,hK⟩ := second_exists J.V J.Φ R t
  exact ⟨parallelRead L K,L,K,hL,hK,rfl⟩

theorem local_pair_unique (J : Gates C) (S : Finset Graph.Site) (R : Mask.Flag (widths b))
    (s t : Seed b n) (s' t' : Seed b n') (N P : PairMap b)
    (modeX : s.1 = s'.1) (hash : s.2.1 = s'.2.1) (modeY : t.1 = t'.1)
    (h : ∃ L R' : LocalMap b,
      firstOutput J.U J.Ψ J.χ S s L ∧ secondOutput J.V J.Φ R t R' ∧ N = parallelRead L R')
    (h' : ∃ L R' : LocalMap b,
      firstOutput J.U J.Ψ J.χ S s' L ∧ secondOutput J.V J.Φ R t' R' ∧ P = parallelRead L R') :
    N.map = P.map := by
  obtain ⟨L,K,hL,hK,rfl⟩ := h
  obtain ⟨L',K',hL',hK',rfl⟩ := h'
  have left := first_unique J.U J.Ψ J.χ S s' L L'
    (by simpa only [firstOutput, modeX, hash] using hL) hL'
  have right := second_unique J.V J.Φ R t' K K'
    (by simpa only [secondOutput, modeY] using hK) hK'
  simp only [parallelRead, QIT.Channel.comp, QIT.Channel.prod, left, right]

theorem at_port_local_unique (J : Gates C)
    (a : BellChoice b n) (c : Coins m k) (i : Fin n)
    (a' : BellChoice b n') (c' : Coins m' k') (i' : Fin n') (N P : PairMap b)
    (mask : BellDraw.mask a.draw i = BellDraw.mask a'.draw i')
    (flag : a.second i = a'.second i')
    (modeX : ((tapeOf a c).1 i).1 = ((tapeOf a' c').1 i').1)
    (hash : ((tapeOf a c).1 i).2.1 = ((tapeOf a' c').1 i').2.1)
    (modeY : ((tapeOf a c).2.1 i).1 = ((tapeOf a' c').2.1 i').1)
    (h : AtPort J a c i N) (h' : AtPort J a' c' i' P) : N.map = P.map := by
  unfold AtPort at h h'
  rw [mask, flag] at h
  exact local_pair_unique J (BellDraw.mask a'.draw i') (a'.second i')
    ((tapeOf a c).1 i) ((tapeOf a c).2.1 i)
    ((tapeOf a' c').1 i') ((tapeOf a' c').2.1 i') N P modeX hash modeY h h'

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.BranchGroup -/
section
/-! # Site factorization before comparison and deletion -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open Graph Layout
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {m k n b : ℕ} {p : ℝ}

private theorem same_port {n' m' k' : ℕ} (C : Ports b) (valid : C.Valid p) (J : Gates C)
    (z : Initial m k b n) (z' : Initial m' k' b n') (i : Fin n) (j : Fin n')
    (trial : trialAt z.1.1.1 i = trialAt z'.1.1.1 j) (extra : z.2 i = z'.2 j)
    (N P : PairMap b)
    (h : AtPort J (chosen C valid z) (initialCoins z) i N)
    (h' : AtPort J (chosen C valid z') (initialCoins z') j P) : N.map = P.map := by
  have labels := congrArg portTrialReport trial
  rw [trial_at_report, trial_at_report] at labels
  obtain ⟨modes,hash⟩ := Prod.mk.inj labels
  obtain ⟨first,second⟩ := Prod.mk.inj modes
  refine at_port_local_unique J (chosen C valid z) (initialCoins z) i
    (chosen C valid z') (initialCoins z') j N P ?_ ?_ ?_ ?_ ?_ h h'
  · let keep (r : PortTrial b) := univ.filter fun q => r.1.2.1 = true ∨ q ∈ r.1.1
    have recover {l : ℕ} (ω : BellDraw b l) (t : Fin l) :
        BellDraw.mask ω t = keep (trialAt ω t) := by
      ext q
      simp [BellDraw.mask, firstMask, trialAt, keep, Mask.mem_portSet]
    change BellDraw.mask z.1.1.1 i = BellDraw.mask z'.1.1.1 j
    rw [recover, recover, trial]
  · have switched := congrArg (fun t : PortTrial b => t.2.2) trial
    have same : i ∈ switches z.1.1.1 ↔ j ∈ switches z'.1.1.1 := by
      simpa [trialAt, switches] using switched
    change picked C z.1.1.1 z.2 i = picked C z'.1.1.1 z'.2 j
    simp only [picked, same, extra]
  · exact first
  · exact hash
  · exact second

/-- The branch response factors on matrix units after regrouping the ports
of each use. The input may have arbitrary coherence between those units. -/
theorem branch_group (C : Ports b) (valid : C.Valid p) (J : Gates C)
    (e : Repair.Port m (Fin k) ≃ Fin n) (x : Fin (m+1) → FineSite b k)
    (Y : Branch b n (Pair b)) (y : Fin (m+1) → Branch b k (Pair b))
    (whole : AtBlock J (chosen C valid (fineSitePort e x).2)
      (initialCoins (fineSitePort e x).2) Y)
    (localSite : ∀ t, AtBlock J (chosen C valid (singleSitePort (x t)).2)
      (initialCoins (singleSitePort (x t)).2) (y t)) :
    ∀ i j u v, Y.map (Matrix.single i j 1) u v =
      ∏ t, (y t).map
        (Matrix.single (localBranchInput b k (groupInput e i t))
          (localBranchInput b k (groupInput e j t)) 1)
        (groupBranch e u t) (groupBranch e v t) := by
  obtain ⟨L,ports,product⟩ := whole
  unfold AtBlock at localSite
  choose l sites products using localSite
  have same (t : Fin (m+1)) (q : Fin k) : (L (e (t,q))).map = (l t q).map := by
    have view : fineView e (fineSitePort e x) (e (t,q)) =
        liftFinePort (fun j => e (t,j))
          (fineView (singleSiteIndex k) (singleSitePort (x t)) q) := by
      rw [fine_view, single_site_view]
    refine same_port C valid J (fineSitePort e x).2 (singleSitePort (x t)).2
      (e (t,q)) q ?_ ?_ _ _ (ports (e (t,q))) (sites t q)
    · exact congrArg Prod.fst view
    · exact congrArg (fun a => a.2.2.2.1) view
  intro i j u v
  rw [product i j u v, ← e.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => ?_
  rw [products t (localBranchInput b k (groupInput e i t))
    (localBranchInput b k (groupInput e j t)) (groupBranch e u t) (groupBranch e v t)]
  simp only [localBranchInput, Equiv.apply_symm_apply]
  refine prod_congr rfl fun q _ => ?_
  rw [same t q]
  rfl

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.PreparedAcross -/
section
/-! # Removing unused output coordinates after local preparations -/

namespace Noncomputability.Sampling
open Finset
open scoped Classical Matrix ComplexOrder
set_option maxHeartbeats 4800000

set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]


variable {A B M R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

/-- If the compression along an isometry is already normalized,
the larger state has no weight or coherence outside its range. -/
theorem normalized_compression (ρ : QIT.State X) (σ : QIT.State Y)
    (V : Matrix Y X ℂ) (iso : Vᴴ * V = 1) (eq : Vᴴ * σ.matrix * V = ρ.matrix) :
    σ.matrix = V * ρ.matrix * Vᴴ := by
  let P := V * Vᴴ
  have herm : Pᴴ = P := by simp [P]
  have proj : P * P = P := by
    calc
      P * P = V * (Vᴴ * V) * Vᴴ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [iso, Matrix.mul_one]
  have full : (P * σ.matrix).trace = 1 := by
    have t := congrArg Matrix.trace eq
    rw [Matrix.trace_mul_cycle, ρ.trace_eq_one] at t
    exact t
  let S := σ.sqrtMatrix
  have self : Sᴴ = S := σ.sqrtMatrix_isHermitian
  have sq : S * S = σ.matrix := σ.sqrtMatrix_mul_self
  have comp : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, proj,
      sub_self, sub_zero]
  have zero : (1 - P) * S = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      self, herm, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), comp,
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle, sq, Matrix.trace_mul_comm,
      Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, σ.trace_eq_one, full, sub_self]
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at zero
  have right : S * P = S := by
    simpa only [Matrix.conjTranspose_mul, self, herm] using
      congrArg Matrix.conjTranspose zero.symm
  calc
    σ.matrix = (P * S) * (S * P) := by rw [← zero, right, sq]
    _ = P * σ.matrix * P := by rw [Matrix.mul_assoc P, Matrix.mul_assoc P, ← Matrix.mul_assoc S, sq]
    _ = V * ρ.matrix * Vᴴ := by rw [← eq]; simp only [P, Matrix.mul_assoc]

/-- It suffices to check the matrix entries on the image of the
basis injection. The two trace-one conditions force all other entries. -/
theorem entropy_of_submatrix (ρ : QIT.State X) (σ : QIT.State Y)
    (e : X → Y) (inj : Function.Injective e)
    (eq : ∀ i j, σ.matrix (e i) (e j) = ρ.matrix i j) :
    σ.vonNeumann = ρ.vonNeumann := by
  let V := QIT.ReferenceIsometry.ofInjective e inj
  have sub : V.matrixᴴ * σ.matrix * V.matrix = ρ.matrix := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [V, QIT.ReferenceIsometry.ofInjective, ite_mul, mul_ite, eq]
  have embed := normalized_compression ρ σ V.matrix V.isometry sub
  have poly := QIT.Matrix.charpoly_isometry_conj V.matrix ρ.matrix V.isometry
  rw [← embed] at poly
  have roots := QIT.Matrix.roots_re_xlog2_sum_eq_of_X_pow_mul_eq
    (Matrix.charpoly_monic σ.matrix).ne_zero (Matrix.charpoly_monic ρ.matrix).ne_zero poly
  rw [σ.pos.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues] at roots
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset]
  congr 1
  simpa [QIT.eigenvalueMultiset, Multiset.map_map, Function.comp_def] using roots

theorem prepare_side_entry (τ : M → QIT.State R) (Q : QIT.Channel A (M × B))
    (X : QIT.CMatrix A) (u v : R × B) :
    (((QIT.Channel.prepare τ).prod (QIT.Channel.idChannel B)).comp Q).map X u v =
      ∑ z, Q.map X (z,u.2) (z,v.2) * (τ z).matrix u.1 v.1 := by
  change QIT.MatrixMap.kron (QIT.Channel.prepare τ).map (QIT.Channel.idChannel B).map
    (Q.map X) u v = _
  rw [QIT.MatrixMap.kron_idChannel_apply_slice]
  change (∑ z, Q.map X (z,u.2) (z,v.2) • (τ z).matrix) u.1 v.1 = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The global preparation can have unused coordinates. The local
preparations must agree on the embedded basis and all input units. -/
theorem prepared_across {I A' B' M' R' : Type} [Fintype I] [DecidableEq I]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype M'] [DecidableEq M'] [Fintype R'] [DecidableEq R']
    (e : A' ≃ (I → A)) (f : M' ≃ (I → M)) (g : B' ≃ (I → B))
    (u : (I → R) → R') (inj : Function.Injective u)
    (Q : QIT.Channel A' (M' × B')) (L : I → QIT.Channel A (M × B))
    (branch : ∀ i j z x y, Q.map (Matrix.single i j 1) (z,x) (z,y) =
      ∏ t, (L t).map (Matrix.single (e i t) (e j t) 1) (f z t,g x t) (f z t,g y t))
    (σ : M' → QIT.State R') (τ : I → M → QIT.State R)
    (law : ∀ z x y, (σ z).matrix (u x) (u y) =
      ∏ t, (τ t (f z t)).matrix (x t) (y t))
    (N : QIT.Channel (I → A) (I → R × B))
    (across : Across (fun t =>
      ((QIT.Channel.prepare (τ t)).prod (QIT.Channel.idChannel B)).comp (L t)) N)
    (ρ : QIT.State A') :
    (((QIT.Channel.prepare σ).prod (QIT.Channel.idChannel B')).applyState
      (Q.applyState ρ)).vonNeumann = (N.applyState (ρ.reindex e)).vonNeumann := by
  let split := Equiv.arrowProdEquivProdArrow I (fun _ => R) (fun _ => B)
  let embed (z : I → R × B) := (u (split z).1,g.symm (split z).2)
  have hi : Function.Injective embed := by
    intro x y h
    exact split.injective (Prod.ext (inj (congrArg Prod.fst h))
      (g.symm.injective (congrArg Prod.snd h)))
  let P := ((QIT.Channel.prepare σ).prod (QIT.Channel.idChannel B')).comp Q
  have unit (i j : A') (x y : I → R × B) :
      P.map (Matrix.single i j 1) (embed x) (embed y) =
        N.map (Matrix.single (e i) (e j) 1) x y := by
    unfold P
    rw [prepare_side_entry, across]
    simp only [embed, branch, law, Equiv.apply_symm_apply, ← prod_mul_distrib,
      prepare_side_entry]
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv f _ _ (fun _ => rfl)
  change (P.applyState ρ).vonNeumann = _
  apply entropy_of_submatrix _ _ embed hi
  intro x y
  change P.map ρ.matrix (embed x) (embed y) = N.map (ρ.reindex e).matrix x y
  rw [QIT.MatrixMap.map_eq_sum_single P.map, QIT.MatrixMap.map_eq_sum_single N.map]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  rw [unit, QIT.State.reindex_matrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

end Noncomputability.Sampling
end

/- Noncomputability.ComparedBranchesModel -/
section
/-! # The comparison branch at a single use -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open Graph Layout
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable {m k n b : ℕ} {p : ℝ}

abbrev Prepared (m k b n : ℕ) := Strings m k b × FinalRecord b n
abbrev SiteRecord (b k : ℕ) := Prepared 0 k b k × (Fin k → Pair b)

def prepareRecord (d : PortRule m k n) (z : PortReports b n) : QIT.State (Prepared m k b n) :=
  (freshWords (d.active (PortRule.full z)) b).prod (QIT.Classical.basisState (d.finish z))

def groupReports (e : Repair.Port m (Fin k) ≃ Fin n) :
    PortReports b n ≃ (Fin (m+1) → PortReports b k) :=
  pairRows (groupPorts e (PortData b)) (groupPorts e (PortData b))

def joinPrepared (e : Repair.Port m (Fin k) ≃ Fin n)
    (x : Fin (m+1) → Prepared 0 k b k) : Prepared m k b n :=
  (fun j => (x j.1.1).1 ((0,j.1.2),j.2), joinFinal e (fun v => (x v).2))

def localBranch (Y : Branch b k (Pair b)) :=
  Y.comp (QIT.Channel.reindex (localBranchInput b k))

/-- The comparison acts on the reports. The output retains the
quantum registers of every port, including those unused later. -/
def siteStep (d : PortRule 0 k k) (Y : Branch b k (Pair b)) :
    QIT.Channel (SiteInput b k) (SiteRecord b k) :=
  ((d.channel b).prod (QIT.Channel.idChannel _)).comp (localBranch Y)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.ComparedBranches -/
section
/-! # A product of single-use comparisons on the entire input matrix -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open Graph Layout
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable {m k n b : ℕ} {p : ℝ}

theorem joinPrepared_injective (e : Repair.Port m (Fin k) ≃ Fin n) :
    Function.Injective (joinPrepared (b := b) e) := by
  intro x y h
  have labels : (fun v => (x v).2) = fun v => (y v).2 :=
    joinFinal_injective e (congrArg Prod.snd h)
  funext v
  refine Prod.ext ?_ (congrFun labels v)
  funext z
  rcases z with ⟨⟨w,i⟩,t⟩
  rw [show w = 0 from Fin.eq_zero w]
  exact congrArg (fun r => r.1 ((v,i),t)) h

private theorem basis_entries {X Y I : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : (I → X) → Y) (inj : Function.Injective e) (z x y : I → X) :
    (QIT.Classical.basisState (e z)).matrix (e x) (e y) =
      ∏ i, (QIT.Classical.basisState (z i)).matrix (x i) (y i) := by
  simp [QIT.Classical.basisState_matrix, Matrix.single_apply, inj.eq_iff,
    Fintype.prod_ite_zero, funext_iff, forall_and]

theorem prepared_records {d : PortRule m k n} {L : Fin (m+1) → PortRule 0 k k}
    (h : RuleCopies d L) (z : PortReports b n) (x y : Fin (m+1) → Prepared 0 k b k) :
    (prepareRecord d z).matrix (joinPrepared d.e x) (joinPrepared d.e y) =
      ∏ v, (prepareRecord (L v) (siteReports d.e z v)).matrix (x v) (y v) := by
  have strings (w : Fin (m+1) → Prepared 0 k b k) (v : Fin (m+1)) :
      (fun u => (joinPrepared d.e w).1 (siteSlots m k (v,u))) = (w v).1 := by
    funext z
    rcases z with ⟨⟨s,i⟩,t⟩
    rw [show s = 0 from Fin.eq_zero s]
    rfl
  simp only [prepareRecord, QIT.State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [prod_mul_distrib, h.fresh, h.finish]
  simp_rw [strings]
  exact congrArg (_ * ·) (basis_entries _ (joinFinal_injective d.e)
    (fun v => (L v).finish (siteReports d.e z v)) (fun v => (x v).2) (fun v => (y v).2))

private theorem local_branch_unit (Y : Branch b k (Pair b)) (i j : SiteInput b k) :
    (localBranch Y).map (Matrix.single i j 1) =
      Y.map (Matrix.single (localBranchInput b k i) (localBranchInput b k j) 1) := by
  exact congrArg Y.map (QIT.MatrixMap.ofReferenceIsometry_ofInjective_single
    (localBranchInput b k) (localBranchInput b k).injective i j)

/-- Each fixed public choice acts locally on the inputs of the corresponding
use. The equality of entropies holds for arbitrary joint density matrices. -/
theorem branch_comparison (C : Ports b) (valid : C.Valid p) (J : Gates C)
    (d : PortRule m k n) (L : Fin (m+1) → PortRule 0 k k) (copy : RuleCopies d L)
    (x : Fin (m+1) → FineSite b k)
    (Y : Branch b n (Pair b)) (y : Fin (m+1) → Branch b k (Pair b))
    (whole : AtBlock J (chosen C valid (fineSitePort d.e x).2)
      (initialCoins (fineSitePort d.e x).2) Y)
    (localSite : ∀ t, AtBlock J (chosen C valid (singleSitePort (x t)).2)
      (initialCoins (singleSitePort (x t)).2) (y t))
    (N : QIT.Channel (Fin (m+1) → SiteInput b k) (Fin (m+1) → SiteRecord b k))
    (across : Across (fun v => siteStep (L v) (y v)) N)
    (ρ : QIT.State (PortWord b n × PortWord b n)) :
    (d.run (Y.applyState ρ)).vonNeumann =
      (N.applyState (ρ.reindex (groupInput d.e))).vonNeumann := by
  rw [PortRule.run, QIT.State.vonNeumann_reindex]
  refine prepared_across (groupInput d.e) (groupReports d.e) (groupPorts d.e (Pair b))
    (joinPrepared d.e) (joinPrepared_injective d.e) Y (fun v => localBranch (y v))
    ?_ (prepareRecord d) (fun v => prepareRecord (L v)) (prepared_records copy)
    N across ρ
  intro i j z a c
  rw [branch_group C valid J d.e x Y y whole localSite i j (z,a) (z,c)]
  refine prod_congr rfl fun v _ => ?_
  rw [local_branch_unit]
  rfl

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FineRulesModel -/
section
/-! # The public comparison rule of one use -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {k b : ℕ} {p : ℝ}

def singleRule (C : Layout.Ports b) (valid : C.Valid p) (V : Masks k) (H : Edges k)
    (x : FineSite b k) : PortRule 0 k k :=
  let z := singleSitePort x
  ⟨singleSiteIndex k, V, H, (withKeeps z.1 (chosen C valid z.2)).flag, initialCoins z.2⟩

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.FineRules -/
section
/-! # The public flags and coins are local to each use -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {m k n Δ b : ℕ} {p F : ℝ}

private theorem decision_lift (f : Fin k → Fin n) (u : Mode) (d : Decision k) :
    decision u (liftDecision f d) = Sum.map id f (decision u d) := by
  rcases u with (_ | (_ | _)) | ⟨⟩
  · rfl
  · rfl
  · rcases d with ⟨_ | _, _ | _, _ | i⟩ <;> rfl
  · rfl

private theorem flags_view (C : Layout.Ports b) (valid : C.Valid p)
    (e : Repair.Port m (Fin k) ≃ Fin n) (z : Keeps n × Initial m k b n) (i : Fin n) :
    let w := (withKeeps z.1 (chosen C valid z.2)).flag
    let q := fineView e z i
    w.1 i = decision (portTrialReport q.1).1.1 q.2.1.1 ∧
    w.2 i = decision (portTrialReport q.1).1.2 q.2.1.2 := by
  have recover (K : Masks n) (s : Fin n → SeedDecision n) :
      BellDraw.kept (restoreDecision K s) = K := by
    ext j
    simp [BellDraw.kept, restoreDecision]
  have h := decision_flags z.2.1.1.1
    (restoreDecision z.1.1 z.2.1.1.2.1.1) (restoreDecision z.1.2 z.2.1.1.2.1.2)
  rw [finalFlags, recover, recover] at h
  change (withKeeps z.1 (chosen C valid z.2)).flag = _ at h
  dsimp only [fineView]
  rw [h, trial_at_report]
  exact ⟨rfl, rfl⟩

private theorem coins_view (e : Repair.Port m (Fin k) ≃ Fin n)
    (z : Keeps n × Initial m k b n) (i : Fin n) :
    initialCoins z.2 (e.symm i) = (fineView e z i).2.2.2.2 := rfl

/-- Grouping the fine draw preserves each direction of the public nomination
rule. A nominated port is translated into the block numbering at its own site. -/
theorem fine_rules (C : Layout.Ports b) (valid : C.Valid p) (r : BellPlan m k Δ b p F)
    (x : Fin (m+1) → FineSite b k) :
    let z := fineSitePort r.e x
    RuleCopies (r.rule (withKeeps z.1 (chosen C valid z.2)).flag (initialCoins z.2))
      (fun v => singleRule C valid r.V r.H (x v)) := by
  intro z
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun v w i j => r.copies (v,i) (w,j), ?_, ?_, ?_⟩
  · intro v i
    have h := (flags_view C valid r.e (fineSitePort r.e x) (r.e (v,i))).1
    have l := (flags_view C valid (singleSiteIndex k) (singleSitePort (x v)) i).1
    rw [fine_view] at h
    rw [single_site_view] at l
    exact h.trans ((decision_lift (fun j => r.e (v,j))
      (portTrialReport (x v i).1).1.1 (x v i).2.1.1).trans
        (congrArg (Sum.map id (fun j => r.e (v,j))) l.symm))
  · intro v i
    have h := (flags_view C valid r.e (fineSitePort r.e x) (r.e (v,i))).2
    have l := (flags_view C valid (singleSiteIndex k) (singleSitePort (x v)) i).2
    rw [fine_view] at h
    rw [single_site_view] at l
    exact h.trans ((decision_lift (fun j => r.e (v,j))
      (portTrialReport (x v i).1).1.2 (x v i).2.1.2).trans
        (congrArg (Sum.map id (fun j => r.e (v,j))) l.symm))
  · intro v i
    have h := coins_view r.e (fineSitePort r.e x) (r.e (v,i))
    have l := coins_view (singleSiteIndex k) (singleSitePort (x v)) i
    rw [Equiv.symm_apply_apply, fine_view] at h
    rw [single_site_view] at l
    exact h.trans l.symm

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FineMass -/
section
/-! # Number the local flags without changing the full experiment -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {m k b n Δ : ℕ} {p F : ℝ}

private theorem decision_mass_lift (f : Fin k → Fin n) (inj : Function.Injective f)
    (a t d : ℝ) (P : Fin k → ℝ) (P' : Fin n → ℝ)
    (onImage : ∀ j, P' (f j) = P j) (offImage : ∀ j, j ∉ Set.range f → P' j = 0)
    (x : Decision k) :
    decisionMass a t d P' (liftDecision f x) = decisionMass a t d P x := by
  have total : ∑ j, P j = ∑ j, P' j :=
    Fintype.sum_of_injective f inj P P' offImage (fun j => (onImage j).symm)
  rcases x with ⟨z,v,_|i⟩ <;> cases z <;> cases v <;>
    simp [decisionMass, liftDecision, proposal, onImage, total]

private theorem decision_preimage (f : Fin k → Fin n)
    (a t d : ℝ) (P' : Fin n → ℝ) (offImage : ∀ j, j ∉ Set.range f → P' j = 0)
    (x : Decision n) (nonzero : decisionMass a t d P' x ≠ 0) :
    ∃ y, liftDecision f y = x := by
  rcases x with ⟨z,v,_|j⟩
  · exact ⟨(z,v,none),rfl⟩
  · by_cases h : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      exact ⟨(z,v,some i),rfl⟩
    · simp [decisionMass, proposal, offImage j h] at nonzero

theorem lift_fine_law (b : ℕ) (f : Fin k → Fin n) (inj : Function.Injective f)
    (p t : ℝ) (P R : Fin k → ℝ) (P' R' : Fin n → ℝ) (coin : Bool → ℝ)
    (onL : ∀ j, P' (f j) = P j) (offL : ∀ j, j ∉ Set.range f → P' j = 0)
    (onR : ∀ j, R' (f j) = R j) (offR : ∀ j, j ∉ Set.range f → R' j = 0) :
    law (finePortMass p t P R coin) (liftFinePort (b := b) f) =
      finePortMass p t P' R' coin := by
  have same (x : FinePort b k) :
      finePortMass p t P R coin x = finePortMass p t P' R' coin (liftFinePort f x) := by
    simp only [finePortMass, liftFinePort, decision_mass_lift f inj _ _ _ _ _ onL offL,
      decision_mass_lift f inj _ _ _ _ _ onR offR]
  have outside (x : FinePort b n) (hx : x ∉ Set.range (liftFinePort f)) :
      finePortMass p t P' R' coin x = 0 := by
    by_contra h
    have left : decisionMass (rawRate p) t (p^3) P' x.2.1.1 ≠ 0 := by
      exact fun zero => h (by simp [finePortMass, zero])
    have right : decisionMass p t (p^3) R' x.2.1.2 ≠ 0 := by
      exact fun zero => h (by simp [finePortMass, zero])
    obtain ⟨u,hu⟩ := decision_preimage f _ _ _ _ offL _ left
    obtain ⟨v,hv⟩ := decision_preimage f _ _ _ _ offR _ right
    exact hx ⟨(x.1,(u,v),x.2.2), by simp only [liftFinePort,hu,hv,Prod.mk.eta]⟩
  funext y
  unfold law
  refine (Fintype.sum_of_injective (liftFinePort f) (lift_fine_injective b f inj) _
    (fun x => if x = y then finePortMass p t P' R' coin x else 0) ?_ ?_).trans (by simp)
  · intro x hx
    simp [outside x hx]
  · intro x
    rw [same]

theorem fine_site_law (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (used : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) :
    law (fun x : Fin (m+1) → FineSite b k => ∏ v, fineSiteMass g p (x v))
      (fineSitePort r.e) = fun z => keepMass p z.1 * initialMass r h up act sw z.2 := by
  let w (i : Fin k) : FinePort b k → ℝ :=
    finePortMass p (typeShare i) (g.rate (p^5) i) (fun j => g.rate (p^5) j i)
      (checkBit g.S (checkBias p) i)
  let u (i : Fin r.n) : FinePort b r.n → ℝ :=
    finePortMass p (r.markRate i) (h.rate (p^5) i) (fun j => h.rate (p^5) j i)
      (coinWeight r.V r.γ (r.e.symm i))
  let lift (i : Fin r.n) := liftFinePort (b := b) (embedAt r.e i)
  have local_law (i : Fin r.n) :
      law (w (r.e.symm i).2) (lift i) = u i := by
    have bias : coinWeight r.V r.γ (r.e.symm i) = checkBit g.S (checkBias p) (r.e.symm i).2 := by
      funext y
      by_cases ok : (r.e.symm i).2 ∈ r.V
      · simp [coinWeight, checkBit, ← sites, ok, fixed_bias r _ ok]
      · simp [coinWeight, checkBit, ← sites, ok]
    dsimp only [u]
    rw [bias]
    have terms := site_rates r g h used edges sites (p^5) (r.e.symm i)
    rw [r.e.apply_symm_apply] at terms
    exact lift_fine_law b _ (embed_injective r.e i) _ _ _ _ _ _ _
      terms.1 terms.2.1 terms.2.2.1 terms.2.2.2
  let a := groupPorts r.e (FinePort b k)
  have weight (x : Fin r.n → FinePort b k) :
      (∏ v, fineSiteMass g p (a x v)) = ∏ i, w (r.e.symm i).2 (x i) := by
    rw [← r.e.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl
  have labels (x : Fin r.n → FinePort b k) :
      fineView r.e (fineSitePort r.e (a x)) = fun i => lift i (x i) := by
    rw [fineSitePort, view_assemble]
    funext i
    change lift i (x (r.e (r.e.symm i))) = _
    rw [r.e.apply_symm_apply]
  have inj : Function.Injective (fineView (b := b) r.e) :=
    Function.LeftInverse.injective (assemble_view r.e)
  funext z
  rw [fine_mass_factor r h up act sw hu ha hs]
  refine Eq.trans ?_ ((congrFun (array_push (fun i => w (r.e.symm i).2) lift) (fineView r.e z)).trans
    (prod_congr rfl fun i _ => congrFun (local_law i) _))
  unfold law
  symm
  refine Fintype.sum_equiv a _ _ fun x => ?_
  dsimp only
  rw [weight]
  refine if_congr ?_ rfl rfl
  rw [← labels x]
  exact inj.eq_iff

theorem fine_site_mass (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (used : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (x : Fin (m+1) → FineSite b k) :
    let z := fineSitePort r.e x
    keepMass p z.1 * initialMass r h up act sw z.2 = ∏ v, fineSiteMass g p (x v) := by
  intro z
  have eq := congrFun (fine_site_law r g h used edges sites up act sw hu ha hs) z
  simpa only [z, law, (fine_site_injective b r.e).eq_iff, Fintype.sum_ite_eq'] using eq.symm

theorem fine_site_support (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (used : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (z : Keeps r.n × Initial m k b r.n)
    (positive : keepMass p z.1 * initialMass r h up act sw z.2 ≠ 0) :
    ∃ x : Fin (m+1) → FineSite b k, fineSitePort r.e x = z := by
  by_contra! miss
  apply positive
  have eq := congrFun (fine_site_law r g h used edges sites up act sw hu ha hs) z
  simpa [law, miss] using eq.symm

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FineProbability -/
section
/-! # The complete public flag at a single site is a probability distribution -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {m k b n Δ : ℕ} {p F : ℝ}

private theorem product_total {I J : Type} [Fintype I] [Fintype J]
    {u : I → ℝ} {v : J → ℝ} (hu : ∑ i, u i = 1) (hv : ∑ j, v j = 1) :
    ∑ z : I × J, u z.1 * v z.2 = 1 := by
  simp only [Fintype.sum_prod_type, ← mul_sum, hv, mul_one, hu]

private theorem trial_total (b : ℕ) (p : ℝ) :
    ∑ z : PortTrial b, portTrialMass p z = 1 := by
  let _ := hash_nonempty b
  simp only [portTrialMass, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    if_true, if_false, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem trial_nonneg (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (z : PortTrial b) :
    0 ≤ portTrialMass p z := by
  have q (x : Bool) : 0 ≤ (if x then p else 1-p) := by
    split
    · exact hp.1.le
    · linarith [hp.2]
  have h : 0 ≤ (if z.1.2.1 then (3:ℝ)/5 else 1-3/5) := by split <;> norm_num
  exact mul_nonneg (by positivity) (mul_nonneg (q _) (q _))

private theorem port_total (b : ℕ) (p t : ℝ) (P R : Fin k → ℝ) (coin : Bool → ℝ)
    (left : ∑ d, decisionMass (rawRate p) t (p^3) P d = 1)
    (right : ∑ d, decisionMass p t (p^3) R d = 1) (hc : ∑ z, coin z = 1) :
    ∑ z : FinePort b k, finePortMass p t P R coin z = 1 := by
  let _ := hash_nonempty b
  have ht : ∑ _ : Hash b, (Fintype.card (Hash b) : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have he : ∑ z : Fin 3 × Mask.Flag (Graph.widths b),
      (1/3:ℝ) * Mask.weight (Graph.widths b) z.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Mask.weight_sum, mul_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  refine Eq.trans ?_ (product_total (trial_total b p)
    (product_total (product_total left right) (product_total ht (product_total he hc))))
  refine sum_congr rfl fun z _ => ?_
  unfold finePortMass
  ac_rfl

theorem fine_site_probability (b : ℕ) (g : OfferGraph k Δ) (p : ℝ)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    (∀ x : FineSite b k, 0 ≤ fineSiteMass g p x) ∧ ∑ x : FineSite b k, fineSiteMass g p x = 1 := by
  obtain ⟨left,right⟩ := g.feasible p typeShare hp adm (OfferGraph.mark_range id)
  have bias (i : Fin k) : checkBias p i ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨A,_⟩ := paired_source (b := b) (1 : Equiv.Perm (Fin k))
    have valid := (g.bias_range A p typeShare hp (OfferGraph.mark_range id) i).2
    obtain ⟨l,r⟩ := g.typed_widths A p id i
    change meanFraction (g.test A p typeShare).p i = _ at l
    change meanFraction (g.test A p typeShare).r i = _ at r
    rw [l,r] at valid
    exact valid
  have coin (i : Fin k) (z : Bool) : 0 ≤ checkBit g.S (checkBias p) i z := by
    by_cases hi : i ∈ g.S
    · cases z
      · exact sub_nonneg.mpr (by simpa only [if_pos hi] using (bias i).2)
      · simpa [checkBit, hi] using (bias i).1
    · cases z <;> simp [checkBit, hi]
  have lx (i : Fin k) := decision_law (rawRate p) (typeShare i) (p^3) (g.rate (p^5) i)
    (left.pos i) (left.budget i) (left.nn i) (left.mark i) left.drop
  have ry (i : Fin k) := decision_law p (typeShare i) (p^3) (fun j => g.rate (p^5) j i)
    (right.pos i) (right.budget i) (right.nn i) (right.mark i) right.drop
  constructor
  · intro x
    refine prod_nonneg fun i _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (trial_nonneg hp _)
      (mul_nonneg ((lx i).1 _) ((ry i).1 _))) (by positivity)) (coin i _))
      (mul_nonneg (by norm_num) (Mask.weight_nonneg _ _))
  · unfold fineSiteMass
    rw [← Fintype.prod_sum]
    refine prod_eq_one fun i _ => port_total b _ _ _ _ _ (lx i).2 (ry i).2 ?_
    simp [checkBit]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FlaggedAcross -/
section
/-! # The entropy of a product channel with public flags -/

namespace Noncomputability.Sampling
open Control Finset
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {I J K A B Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Z] [DecidableEq Z]

theorem cq_injected (E : QIT.Ensemble J B) (E' : QIT.Ensemble K Z)
    (e : J → K) (inj : Function.Injective e)
    (weights : (fun k => (E'.probs k : ℝ)) = law (fun j => (E.probs j : ℝ)) e)
    (branch : ∀ j, (E'.states (e j)).vonNeumann = (E.states j).vonNeumann) :
    E'.cqState.vonNeumann = E.cqState.vonNeumann := by
  rw [QIT.cqState_vonNeumann, QIT.cqState_vonNeumann]
  refine congrArg₂ (· + ·) ?_ ?_
  · change bits (fun k => (E'.probs k : ℝ)) = bits (fun j => (E.probs j : ℝ))
    rw [weights, injective_bits _ e inj]
  · have w (k : K) : (E'.probs k : ℝ) = law (fun j => (E.probs j : ℝ)) e k :=
      congrFun weights k
    simp_rw [w, law, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp [ite_mul, branch]

/-- The larger flag alphabet can include impossible outcomes.
No factorization of the input or the conditional states is required. -/
theorem flagged_across (q : J → ℝ) (nn : ∀ j, 0 ≤ q j) (one : ∑ j, q j = 1)
    (F : J → QIT.Channel A B) (N : QIT.Channel A (J × B))
    (flag : WithFlags q F N) (N' : QIT.Channel (I → A) (I → J × B))
    (hN : Across (fun _ => N) N') (ρ : QIT.State (I → A))
    (E : QIT.Ensemble K Z) (e : (I → J) → K) (inj : Function.Injective e)
    (weights : (fun k => (E.probs k : ℝ)) = law (fun x => ∏ i, q (x i)) e)
    (branch : ∀ x (L : QIT.Channel (I → A) (I → B)), Across (fun i => F (x i)) L →
      (E.states (e x)).vonNeumann = (L.applyState ρ).vonNeumann) :
    E.cqState.vonNeumann = (N'.applyState ρ).vonNeumann := by
  let p (x : I → J) := ∏ i, q (x i)
  have lo : ∀ x, 0 ≤ p x := fun _ => prod_nonneg fun _ _ => nn _
  have total : ∑ x, p x = 1 :=
    (Fintype.prod_sum (fun _ : I => q)).symm.trans (prod_eq_one fun _ _ => one)
  choose L hl using fun x : I → J => across_exists (fun i => F (x i))
  obtain ⟨D,prob,state,out⟩ := flags_output p lo total L _
    (flags_across flag hN L hl) ρ
  have eq : E.cqState.vonNeumann = D.cqState.vonNeumann := by
    refine cq_injected D E e inj ?_ ?_
    · rw [funext prob]
      exact weights
    · intro x
      rw [state]
      exact branch x (L x) (hl x)
  rw [eq, ← out, QIT.Channel.applyState_comp, QIT.Channel.reindex_applyState,
    QIT.State.vonNeumann_reindex]

end Noncomputability.Sampling
end

/- Noncomputability.StageComparison -/
section
/-! # One comparison channel at every stage -/

namespace Noncomputability
open Nat.Partrec Graph Control Sharing Switching ReferencePurity RealPauli Finset
open Layout Sampling Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem stage_comparison_of_flags {k x : ℕ} (G : OfferGraph k k) :
    let b := 2 * x^40
    let p := (x : ℝ)⁻¹
    ∀ (C : Ports b) (valid : C.Valid p) (J : Gates C)
      (Y : FineSite b k → Branch b k (Pair b))
      (Q : QIT.Channel (SiteInput b k) (FineSite b k × SiteRecord b k)),
      (∀ w, AtBlock J (chosen C valid (singleSitePort w).2)
        (initialCoins (singleSitePort w).2) (Y w)) →
      (∀ w : FineSite b k, 0 ≤ fineSiteMass G p w) →
      (∑ w : FineSite b k, fineSiteMass G p w = 1) →
      WithFlags (fineSiteMass G p)
        (fun w => siteStep (singleRule C valid G.S G.H w) (Y w)) Q →
      StageComparison G x C Q := by
  intro b p C valid J Y Q build nonneg total flags
  refine ⟨valid,J,?_⟩
  intro m r h up act nn one used edges sites hu ha available
  obtain ⟨P⟩ := available
  refine ⟨P,?_⟩
  intro Q' hQ ρ
  rw [provisional_comparison P ρ nn one]
  refine flagged_across _ nonneg total _ Q flags Q' hQ (ρ.reindex (groupInput r.e))
    _ (fineSitePort r.e) (fine_site_injective b r.e) ?_ ?_
  · rw [fine_site_law r G h used edges sites up act act hu ha ha]
    funext z
    change keepMass p z.1 * (P.flags.probs z.2 : ℝ) = _
    rw [P.weights]
  · intro w N hN
    have copy := fine_rules C valid r w
    dsimp only at copy
    rw [edges, sites] at copy
    let z := fineSitePort r.e w
    let d := r.rule (withKeeps z.1 (chosen C valid z.2)).flag (initialCoins z.2)
    exact branch_comparison C valid J d
      (fun v => singleRule C valid G.S G.H (w v)) copy w
      (P.branch z.2) (fun v => Y (w v)) (P.build z.2) (fun v => build (w v))
      N hN ρ

theorem stage_comparison_exists {k x : ℕ} (G : OfferGraph k k) :
    let b := 2 * x^40
    let p := (x : ℝ)⁻¹
    ∀ C : Ports b, C.Valid p → p ∈ Set.Ioc (0:ℝ) (1/10) →
      (k : ℝ) * p^5 ≤ rawRate p / 2 →
      ∃ Q : QIT.Channel (SiteInput b k) (FineSite b k × SiteRecord b k),
        StageComparison G x C Q := by
  intro b p C valid hp adm
  obtain ⟨J⟩ := gates_exist C (dvd_mul_right 2 _)
  choose Y build using fun w : FineSite b k =>
    at_block_exists J (chosen C valid (singleSitePort w).2) (initialCoins (singleSitePort w).2)
  obtain ⟨nn,total⟩ := fine_site_probability b G p hp adm
  obtain ⟨Q,flags⟩ := with_flags_exists _ nn total
    (fun w => siteStep (singleRule C valid G.S G.H w) (Y w))
  exact ⟨Q,stage_comparison_of_flags G C valid J Y Q build nn total flags⟩

/-- At every stage the same finite channel works simultaneously for all
blocklengths, plans and joint input states. -/
theorem StageGraphs.comparison {T : Code → PermutationTest} (a : StageGraphs T) (i : Stage) :
    let b := a.bitsAt i
    let k := a.k i.1
    ∃ (C : Ports b) (Q : QIT.Channel (a.inputAt i) (FineSite b k × SiteRecord b k)),
      StageComparison (a.G i.1) (a.scale i) C Q := by
  intro b k
  let x := a.scale i
  let p := (x : ℝ)⁻¹
  obtain ⟨hx,pos,small,adm⟩ := a.scale_bounds i
  have hp : p ≤ 1/10 := small.trans (by norm_num)
  let q : Fraction := (1,0,x-1)
  have value : q.val = p := by
    rw [Fraction.val_eq]
    change ((1 : ℕ) - (0 : ℕ) : ℝ) / ((↑(x - 1) : ℝ) + 1) = _
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel hx]
    simp [p,x]
  have range : q.val ∈ Set.Icc (0:ℝ) 1 := by
    rw [value]
    exact ⟨pos.le,hp.trans (by norm_num)⟩
  obtain ⟨_,_,_,_,_,_,_,_,chooseC⟩ := switch_channels (α := Unit) (Primrec.const b)
    (fun _ => q) (Primrec.const q) (fun _ => range)
  obtain ⟨C,valid,_⟩ := chooseC () (stageScale_width (a.k i.1) i.2)
  rw [value] at valid
  obtain ⟨Q,comp⟩ := stage_comparison_exists (a.G i.1) (x := x) C valid ⟨pos,hp⟩ adm
  exact ⟨C,Q,comp⟩

end Noncomputability
end

/- Noncomputability.NumberingModel -/
section
/-! # Numerical coordinates for finite families with varying alphabets -/

namespace Noncomputability

/-- Programs are total. Their values are specified only on valid coordinates. -/
def ComputedOn {I A B : Type} [Primcodable A] [Primcodable B] (q : I → A) (x : I → B) :
    Prop := ∃ f : A → B, Computable f ∧ ∀ i, f (q i) = x i

/-- A rational matrix entry in coordinates q. -/
def EntryOn {I A : Type} [Primcodable A] (q : I → A) (x : I → ℂ) : Prop :=
  ∃ f : A → Fraction, Computable f ∧ ∀ i, x i = ((f (q i)).rat : ℂ)

/-- A numbering includes its exact range, which can depend on the stage. -/
structure Numbering (X : Type) where
  size : ℕ
  equiv : X ≃ Fin size

namespace Numbering
variable {X Y : Type}

def index (e : Numbering X) (x : X) := (e.equiv x).val

def fin (n : ℕ) : Numbering (Fin n) := ⟨n, Equiv.refl _⟩

def word (b : ℕ) : Numbering (Sharing.Word b) := ⟨2^b, Binary.wordEquiv b⟩

def pair (e : Numbering X) (f : Numbering Y) : Numbering (X × Y) :=
  ⟨e.size * f.size, (e.equiv.prodCongr f.equiv).trans finProdFinEquiv⟩

def array (n : ℕ) (e : Numbering X) : Numbering (Fin n → X) :=
  ⟨e.size^n, (Equiv.piCongrRight fun _ => e.equiv).trans finFunctionFinEquiv⟩

def along (e : Numbering Y) (g : X ≃ Y) : Numbering X :=
  ⟨e.size, g.trans e.equiv⟩

/-- Append one finite coordinate to the tuple of program arguments. -/
def extend {I A : Type} {S : I → Type} (q : I → A) (e : ∀ i, Numbering (S i)) :
    (Σ i, S i) → A × ℕ := fun z => (q z.1, (e z.1).index z.2)

end Numbering
end Noncomputability
end

/- Noncomputability.SiteIndexModel -/
section
/-! # Coordinates for the two inputs at a site and the test symbols -/

namespace Noncomputability
open Sampling.Pivot.ReportDraw

def atomNumber (b : ℕ) : Numbering (Atom b) :=
  (Numbering.word (Graph.total b)).along
    { toFun := fun i => i 0
      invFun := fun x _ => x
      left_inv := by intro i; funext j; rw [Fin.eq_zero j]
      right_inv := fun _ => rfl }

def pairNumber (b : ℕ) : Numbering (Pair b) :=
  (atomNumber b).pair (atomNumber b)

def inputNumber (b k : ℕ) : Numbering (SiteInput b k) :=
  Numbering.array k (pairNumber b)

def symbolNumber (b : ℕ) : Numbering (Symbols b) :=
  (Numbering.word b).pair (Numbering.word b)

def symbolRows (b k : ℕ) : Numbering (Fin k → Symbols b) :=
  Numbering.array k (symbolNumber b)

end Noncomputability
end

/- Noncomputability.SelectedComparisonModel -/
section
/-! # Fixing the one-use comparison channel before computing its entries -/

noncomputable section
namespace Noncomputability
open Nat.Partrec Graph Control Sharing Layout Sampling Sampling.Pivot Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The comparison uses the selected graph layout. The auxiliary input is
fixed to the all-zero word. The two instruments may use any implementation
with the prescribed action on the Pauli basis. -/
structure SelectedComparison (b : ℕ) {k : ℕ} (G : OfferGraph k k) (p : ℝ) where
  C : Ports b
  control : C.control = L b
  helper : C.helper = W b
  valid : C.Valid p
  J : Gates C
  fresh : J.χ = freshWords (∅ : Finset (Fin 1)) (Graph.total b)
  Y : FineSite b k → ReportDraw.Branch b k (Pair b)
  build : ∀ w, AtBlock J (chosen C valid (singleSitePort w).2)
    (initialCoins (singleSitePort w).2) (Y w)
  Q : QIT.Channel (SiteInput b k) (FineSite b k × SiteRecord b k)
  flags : WithFlags (fineSiteMass G p)
    (fun w => siteStep (singleRule C valid G.S G.H w) (Y w)) Q

namespace StageGraphs
variable {T : Code → PermutationTest} (a : StageGraphs T)

abbrev outputAt (t : Stage) :=
  FineSite (a.bitsAt t) (a.k t.1) × SiteRecord (a.bitsAt t) (a.k t.1)

abbrev selectedAt (t : Stage) :=
  SelectedComparison (a.bitsAt t) (a.G t.1) (a.scale t : ℝ)⁻¹

/-- One program covers all stages and all matrix units. The output
numbering can be chosen independently of the order used by Fintype. -/
def Entries (S : ∀ t, a.selectedAt t) (e : ∀ t, Numbering (a.outputAt t)) : Prop :=
  ∃ E : Stage × ℕ × ℕ × ℕ × ℕ → Fraction, Computable E ∧
    ∀ t (i j : a.inputAt t) (u v : a.outputAt t),
      (S t).Q.map (Matrix.single i j 1) u v =
        ((E (t, (inputNumber (a.bitsAt t) (a.k t.1)).index i, (e t).index u,
          (inputNumber (a.bitsAt t) (a.k t.1)).index j, (e t).index v)).rat : ℂ)

end StageGraphs
end Noncomputability
end
end

/- Noncomputability.SelectComparison -/
section
/-! # Choosing a comparison channel with the specified layout and auxiliary state -/

namespace Noncomputability
open Nat.Partrec Graph Control Sharing Switching Layout Sampling Sampling.Pivot Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {T : Code → PermutationTest} (a : StageGraphs T)

theorem Layout.selected_ports (b : ℕ) (hb : 8 ≤ b) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ∃ C : Ports b, C.control = L b ∧ C.helper = W b ∧ C.Valid p := by
  obtain ⟨_,id,expand,one,small⟩ := Layout.selected b hb
  obtain ⟨U,act⟩ := Mask.displacements (widths b) (Layout.labels b)
  obtain ⟨R,hR⟩ := Graph.switch_flags b
  obtain ⟨P,hP,_⟩ := mask_branches b U act
  obtain ⟨Q,hQ,_⟩ := half_branches b U act
  let fair : FlagLaw (Finset Site) :=
    { weight := fun _ => (Fintype.card (Finset Site) : ℝ)⁻¹
      nonneg := fun _ => by positivity
      sum_one := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by positivity) }
  let switched : FlagLaw (Mask.SwitchFlag (widths b)) :=
    ⟨Mask.switchWeight _ p,Mask.switchWeight_nonneg _ _ hp.1 hp.2,Mask.switchWeight_sum _ _⟩
  let T := fun u => Q (Mask.choice (widths b) R u)
  exact ⟨⟨L b,W b,U,R,P,Q,T,fair,halfLaw b,switched,Fintype.equivFin _,Fintype.equivFin _⟩,
    rfl,rfl,id,expand,one,small,act,hR,(fun _ => rfl),(fun _ => rfl),(fun _ => rfl),
    hP,hQ,(fun u => hQ (Mask.choice (widths b) R u))⟩

theorem selected_gates {b : ℕ} {p : ℝ} (C : Ports b) (h : C.Valid p) :
    ∃ J : Gates C, J.χ = freshWords (∅ : Finset (Fin 1)) (Graph.total b) := by
  obtain ⟨Φ,store,chooseReport⟩ := pair_instruments C.control C.helper C.U
  choose Ψ report using fun (h : Hash b) (t : Bool) => chooseReport t h
  let χ := freshWords (∅ : Finset (Fin 1)) (Graph.total b)
  have pure : χ.vonNeumann = 0 := by simp [χ, fresh_words_entropy]
  exact ⟨⟨C.U,C.U,h.signs,h.signs,Φ,Ψ,χ,store,report,pure⟩,rfl⟩

theorem StageGraphs.selected_law (t : Stage) :
    let mass := fineSiteMass (b := a.bitsAt t) (a.G t.1) (a.scale t : ℝ)⁻¹
    (∀ w, 0 ≤ mass w) ∧ ∑ w, mass w = 1 := by
  obtain ⟨_,pos,small,adm⟩ := a.scale_bounds t
  exact fine_site_probability _ _ _ ⟨pos,small.trans (by norm_num)⟩ adm

theorem StageGraphs.selected_exists (t : Stage) :
    Nonempty (a.selectedAt t) := by
  obtain ⟨_,pos,small,_⟩ := a.scale_bounds t
  obtain ⟨C,hL,hW,valid⟩ := selected_ports (a.bitsAt t)
    (stageScale_width (a.k t.1) t.2) (a.scale t : ℝ)⁻¹ ⟨pos.le,small.trans (by norm_num)⟩
  obtain ⟨J,fresh⟩ := selected_gates C valid
  choose Y build using fun w : FineSite (a.bitsAt t) (a.k t.1) =>
    at_block_exists J (chosen C valid (singleSitePort w).2) (initialCoins (singleSitePort w).2)
  obtain ⟨nn,total⟩ := a.selected_law t
  obtain ⟨Q,flags⟩ := with_flags_exists _ nn total
    (fun w => siteStep (singleRule C valid (a.G t.1).S (a.G t.1).H w) (Y w))
  exact ⟨⟨C,hL,hW,valid,J,fresh,Y,build,Q,flags⟩⟩

theorem StageGraphs.selected_comparison (t : Stage) (S : a.selectedAt t) :
    StageComparison (a.G t.1) (a.scale t) S.C S.Q := by
  obtain ⟨nn,total⟩ := a.selected_law t
  exact stage_comparison_of_flags _ S.C S.valid S.J S.Y S.Q S.build nn total S.flags

end Noncomputability
end

/- Noncomputability.NumericalInputs -/
section
/-! # Total programs for valid coordinates -/

namespace Noncomputability
open Numbering
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {I A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {q : I → A} {x : I → B} {y : I → C}

theorem ComputedOn.input (q : I → A) : ComputedOn q q := by
  exact ⟨id,Computable.id,fun _ => rfl⟩

theorem ComputedOn.const (q : I → A) (c : B) : ComputedOn q (fun _ => c) := by
  exact ⟨_,Computable.const c,fun _ => rfl⟩

theorem ComputedOn.of_eq (h : ComputedOn q x) {z : I → B} (eq : ∀ i, x i = z i) :
    ComputedOn q z := by
  rw [← funext eq]
  exact h

theorem ComputedOn.pair (h : ComputedOn q x) (k : ComputedOn q y) :
    ComputedOn q (fun i => (x i,y i)) := by
  obtain ⟨f,hf,fx⟩ := h
  obtain ⟨g,hg,gy⟩ := k
  exact ⟨_,hf.pair hg,fun i => Prod.ext (fx i) (gy i)⟩

theorem ComputedOn.comp (h : ComputedOn q x) {f : B → C} (hf : Computable f) :
    ComputedOn q (fun i => f (x i)) := by
  obtain ⟨g,hg,eq⟩ := h
  exact ⟨_,hf.comp hg,fun i => congrArg f (eq i)⟩

theorem ComputedOn.comp₂ {D : Type} [Primcodable D] (h : ComputedOn q x)
    (k : ComputedOn q y) {f : B → C → D} (hf : Computable₂ f) :
    ComputedOn q (fun i => f (x i) (y i)) := by
  exact (h.pair k).comp hf

theorem ComputedOn.weaken {S : I → Type} (h : ComputedOn q x)
    (e : ∀ i, Numbering (S i)) :
    ComputedOn (extend q e) (fun z => x z.1) := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨fun z => f z.1,hf.comp Computable.fst,fun z => eq z.1⟩

theorem ComputedOn.last {S : I → Type} (q : I → A) (e : ∀ i, Numbering (S i)) :
    ComputedOn (extend q e) (fun z => (e z.1).index z.2) := by
  exact ⟨_,Computable.snd,fun _ => rfl⟩

theorem Numbering.size_eq {X : Type} [Fintype X] (e : Numbering X) :
    e.size = Fintype.card X := by
  exact (Fintype.card_fin e.size).symm.trans (Fintype.card_congr e.equiv.symm)

theorem Numbering.left {X Y : Type} (e : Numbering X) (f : Numbering Y) (z : X × Y) :
    (e.pair f).index z / f.size = e.index z.1 := by
  exact congrArg (fun z => z.1.val)
    (finProdFinEquiv.symm_apply_apply (e.equiv z.1,f.equiv z.2))

theorem Numbering.right {X Y : Type} (e : Numbering X) (f : Numbering Y) (z : X × Y) :
    (e.pair f).index z % f.size = f.index z.2 := by
  exact congrArg (fun z => z.2.val)
    (finProdFinEquiv.symm_apply_apply (e.equiv z.1,f.equiv z.2))

theorem Numbering.at_index {X : Type} {n : ℕ} (e : Numbering X)
    (w : Fin n → X) (j : Fin n) :
    Binary.digit e.size ((array n e).index w) j.val = e.index (w j) := by
  exact Binary.digit_eq (fun i => e.equiv (w i)) j

theorem ComputedOn.left {X Y : I → Type} {e : ∀ i, Numbering (X i)}
    {f : ∀ i, Numbering (Y i)} {z : ∀ i, X i × Y i}
    (h : ComputedOn q (fun i => ((e i).pair (f i)).index (z i)))
    (hf : ComputedOn q (fun i => (f i).size)) :
    ComputedOn q (fun i => (e i).index (z i).1) := by
  exact (h.comp₂ hf Primrec.nat_div.to_comp).of_eq fun i => (e i).left (f i) (z i)

theorem ComputedOn.right {X Y : I → Type} {e : ∀ i, Numbering (X i)}
    {f : ∀ i, Numbering (Y i)} {z : ∀ i, X i × Y i}
    (h : ComputedOn q (fun i => ((e i).pair (f i)).index (z i)))
    (hf : ComputedOn q (fun i => (f i).size)) :
    ComputedOn q (fun i => (f i).index (z i).2) := by
  exact (h.comp₂ hf Primrec.nat_mod.to_comp).of_eq fun i => (e i).right (f i) (z i)

theorem ComputedOn.lookup {X : I → Type} {n : I → ℕ} {e : ∀ i, Numbering (X i)}
    {w : ∀ i, Fin (n i) → X i}
    (h : ComputedOn q (fun i => (array (n i) (e i)).index (w i)))
    (he : ComputedOn q (fun i => (e i).size))
    (j : ∀ i, Fin (n i)) (hj : ComputedOn q (fun i => (j i).val)) :
    ComputedOn q (fun i => (e i).index (w i (j i))) := by
  have power := he.comp₂ hj Binary.pow_rec.to_comp
  exact ((h.comp₂ power Primrec.nat_div.to_comp).comp₂ he Primrec.nat_mod.to_comp).of_eq
    fun i => (e i).at_index (w i) (j i)

end Noncomputability
end

/- Noncomputability.EntryArithmetic -/
section
/-! # Rational entries under finite sums and products -/

namespace Noncomputability
open Numbering
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {I A B : Type} [Primcodable A] [Primcodable B] {q : I → A} {x y : I → ℂ}

theorem EntryOn.named :
    EntryOn q x ↔ ∃ g : A → ℝ, Named g ∧ ∀ i, x i = (g (q i) : ℂ) := by
  constructor
  · rintro ⟨f,hf,eq⟩
    refine ⟨fun a => (f a).val,⟨_,hf,fun _ => rfl⟩,fun i => ?_⟩
    rw [eq]
    exact (Complex.ofReal_ratCast _).symm
  · rintro ⟨g,⟨f,hf,val⟩,eq⟩
    refine ⟨f,hf,fun i => ?_⟩
    rw [eq, ← val, Fraction.val, Complex.ofReal_ratCast]

theorem ComputedOn.entry {f : I → Fraction} (h : ComputedOn q f) :
    EntryOn q (fun i => ((f i).rat : ℂ)) := by
  obtain ⟨g,hg,eq⟩ := h
  exact ⟨_,hg,fun i => by rw [eq]⟩

theorem EntryOn.const (q : I → A) (r : ℚ) :
    EntryOn q (fun _ => (r : ℂ)) := by
  exact named.mpr ⟨_,Named.ratConst r,fun _ => Complex.ofReal_ratCast r |>.symm⟩

theorem EntryOn.of_eq (h : EntryOn q x) (eq : ∀ i, x i = y i) : EntryOn q y := by
  rw [← funext eq]
  exact h

theorem EntryOn.add (h : EntryOn q x) (k : EntryOn q y) :
    EntryOn q (fun i => x i + y i) := by
  obtain ⟨f,hf,ex⟩ := named.mp h
  obtain ⟨g,hg,ey⟩ := named.mp k
  refine named.mpr ⟨_,hf.add hg,fun i => ?_⟩
  rw [ex,ey,Complex.ofReal_add]

theorem EntryOn.sub (h : EntryOn q x) (k : EntryOn q y) :
    EntryOn q (fun i => x i - y i) := by
  obtain ⟨f,hf,ex⟩ := named.mp h
  obtain ⟨g,hg,ey⟩ := named.mp k
  refine named.mpr ⟨_,hf.sub hg,fun i => ?_⟩
  rw [ex,ey,Complex.ofReal_sub]

theorem EntryOn.mul (h : EntryOn q x) (k : EntryOn q y) :
    EntryOn q (fun i => x i * y i) := by
  obtain ⟨f,hf,ex⟩ := named.mp h
  obtain ⟨g,hg,ey⟩ := named.mp k
  refine named.mpr ⟨_,hf.mul hg,fun i => ?_⟩
  rw [ex,ey,Complex.ofReal_mul]

theorem EntryOn.inv (h : EntryOn q x) : EntryOn q (fun i => (x i)⁻¹) := by
  obtain ⟨f,hf,eq⟩ := named.mp h
  exact named.mpr ⟨_,hf.inv,fun i => by rw [eq, Complex.ofReal_inv]⟩

theorem EntryOn.choose {p : I → Bool} (c : ComputedOn q p)
    (h : EntryOn q x) (k : EntryOn q y) :
    EntryOn q (fun i => if p i then x i else y i) := by
  obtain ⟨b,hb,test⟩ := c
  obtain ⟨f,hf,ex⟩ := named.mp h
  obtain ⟨g,hg,ey⟩ := named.mp k
  refine named.mpr ⟨_,Named.cond hb hf hg,fun i => ?_⟩
  simp only [test,ex,ey,apply_ite Complex.ofReal]

theorem EntryOn.weaken {S : I → Type} (h : EntryOn q x) (e : ∀ i, Numbering (S i)) :
    EntryOn (extend q e) (fun z => x z.1) := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨fun z => f z.1,hf.comp Computable.fst,fun z => eq z.1⟩

theorem EntryOn.sum {S : I → Type} [∀ i, Fintype (S i)]
    (e : ∀ i, Numbering (S i)) (n : ComputedOn q (fun i => (e i).size))
    {u : ∀ i, S i → ℂ}
    (h : EntryOn (extend q e) (fun z => u z.1 z.2)) :
    EntryOn q (fun i => ∑ j, u i j) := by
  obtain ⟨d,hd,size⟩ := n
  obtain ⟨f,hf,ex⟩ := named.mp h
  refine named.mpr ⟨_,Named.finSum hd hf,fun i => ?_⟩
  change _ = (((∑ j : Fin (d (q i)), f (q i, j.val)) : ℝ) : ℂ)
  rw [size, Complex.ofReal_sum]
  apply Fintype.sum_equiv (e i).equiv
  intro j
  exact ex ⟨i,j⟩

theorem EntryOn.prod {S : I → Type} [∀ i, Fintype (S i)]
    (e : ∀ i, Numbering (S i)) (n : ComputedOn q (fun i => (e i).size))
    {u : ∀ i, S i → ℂ}
    (h : EntryOn (extend q e) (fun z => u z.1 z.2)) :
    EntryOn q (fun i => ∏ j, u i j) := by
  obtain ⟨d,hd,size⟩ := n
  obtain ⟨f,hf,ex⟩ := named.mp h
  refine named.mpr ⟨_,Named.finProd hd hf,fun i => ?_⟩
  change _ = (((∏ j : Fin (d (q i)), f (q i, j.val)) : ℝ) : ℂ)
  rw [size, Complex.ofReal_prod]
  apply Fintype.prod_equiv (e i).equiv
  intro j
  exact ex ⟨i,j⟩

end Noncomputability
end

/- Noncomputability.PayloadProgram -/
section
/-! # Exact arithmetic for one payload projector -/

noncomputable section
namespace Noncomputability.Layout
open Sharing Graph Survival FlagTables Primrec
set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 600000

private def readColumn (b v : ℕ) : Word b :=
  (Binary.wordEquiv b).symm (Fin.ofNat _ v)

private def shiftLabel (b v : ℕ) :=
  physical (L b) (W b) (payload (readColumn b v, 0))

private theorem shiftLabel_rec {α : Type} [Primcodable α] {b v : α → ℕ}
    (hb : Primrec b) (hv : Primrec v) :
    LRec fun a => shiftLabel (b a) (v a) := by
  have read : WRec fun a => readColumn (b a) (v a) := by
    refine (nat_mod.comp hv (Binary.pow_rec.comp (const 2) hb)).of_eq fun a => ?_
    simp only [readColumn, Equiv.apply_symm_apply, Fin.val_ofNat]
  have data : DRec (b := b) (fun a =>
      ((0, Graph.join (b a) (readColumn (b a) (v a), 0)), 0)) :=
    ⟨fun _ => ⟨wzero, wzero⟩, read.concat (wzero (r := b)) hb, fun _ => ⟨wzero, wzero⟩⟩
  have raw : DRec (fun a => pack (b a) (payload (readColumn (b a) (v a),0))) := by
    simpa only [payload, AddEquiv.apply_symm_apply] using data
  have h := forward_rec hb (flat_label_rec hb raw)
  simp only [transport_apply] at h
  exact h

private def codeSign (t : ℕ) : Fraction :=
  if t = 0 then (1,0,0) else (0,1,0)

private theorem codeSign_rec : Primrec codeSign :=
  Primrec.ite (Primrec.eq.comp .id (const 0)) (const (1,0,0)) (const (0,1,0))

private theorem codeSign_val (t : ZMod 2) :
    ((codeSign t.val).rat : ℂ) = RealPauli.sign t := by
  simp only [codeSign, ZMod.val_eq_zero, RealPauli.sign]
  split <;> simp [Fraction.rat]

private def payloadTerm (b y i j v : ℕ) : Fraction :=
  let z := shiftLabel b v
  let row := Binary.rowsEquiv (Graph.total b) 1
  if i = Binary.add (Graph.total b) 1 j (row z.1) then
    (codeSign (Binary.overlap b y v % 2)).times
      (codeSign (Binary.pairing (Graph.total b) 1 (row z.2) j))
  else (0,0,0)

private theorem payloadTerm_rec {α : Type} [Primcodable α] {b y i j v : α → ℕ}
    (hb : Primrec b) (hy : Primrec y) (hi : Primrec i) (hj : Primrec j) (hv : Primrec v) :
    Primrec fun a => payloadTerm (b a) (y a) (i a) (j a) (v a) := by
  have hz := shiftLabel_rec hb hv
  have hw := total_rec hb
  exact Primrec.ite (Primrec.eq.comp hi (Binary.add_comp hw (const 1) hj (hz.left hw (const 1))))
    (Fraction.times_rec.comp
      (codeSign_rec.comp (nat_mod.comp (Binary.overlap_rec hb hy hv) (const 2)))
      (codeSign_rec.comp (Binary.pairing_comp hw (const 1) (hz.right hw (const 1)) hj)))
    (const (0,0,0))

private theorem payloadTerm_val {b : ℕ} (y v : Word b) (i j : Rows (Graph.total b) 1) :
    ((payloadTerm b (Binary.wordEquiv b y)
        (Binary.rowsEquiv (Graph.total b) 1 i) (Binary.rowsEquiv (Graph.total b) 1 j)
        (Binary.wordEquiv b v)).rat : ℂ) =
      RealPauli.sign (dot y v) * RealPauli.W (physical (L b) (W b) (payload (v,0))) i j := by
  have read : readColumn b (Binary.wordEquiv b v) = v := by
    simp [readColumn, Fin.ofNat_eq_cast]
  have shift (z : Rows (Graph.total b) 1) :
      (Binary.rowsEquiv (Graph.total b) 1 i).val = (Binary.rowsEquiv (Graph.total b) 1 z).val
        ↔ i = z := Fin.ext_iff.symm.trans (Binary.rowsEquiv _ _).injective.eq_iff
  simp only [payloadTerm, shiftLabel, read, Binary.add_eq, shift, Binary.pairing_eq,
    RealPauli.W_apply]
  split
  · rw [Fraction.rat_times, Rat.cast_mul, ← ZMod.val_natCast, Binary.overlap_eq,
      codeSign_val, codeSign_val]
  · simp [Fraction.rat]

/-- The program uses the ordinary binary word codes for both register indices.
The Fourier sum has a signed integer numerator and denominator two to the b. -/
theorem payload_entry_program :
    ∃ E : ℕ × ℕ × ℕ × ℕ → Fraction, Primrec E ∧
      ∀ b (y : Word b) (i j : Sampling.Pivot.ReportDraw.Atom b),
        Graph.payloadProjector (L b) (W b) y i j =
          ((E (b, (Binary.wordEquiv b y).val,
            (Binary.wordEquiv (Graph.total b) (i 0)).val,
            (Binary.wordEquiv (Graph.total b) (j 0)).val)).rat : ℂ) := by
  let Args := ℕ × ℕ × ℕ × ℕ
  let f (x : Args) := payloadTerm x.1 x.2.1 x.2.2.1 x.2.2.2
  let size (x : Args) := 2^x.1
  have hs : Primrec size := Binary.pow_rec.comp (const 2) fst
  have hf : Primrec₂ f :=
    (payloadTerm_rec (fst.comp fst) (fst.comp (snd.comp fst))
      (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst))) snd).to₂
  refine ⟨fun x => (Fraction.sum (size x) (f x)).over (size x),
    Fraction.over_rec.comp (Fraction.sum_rec hs hf) hs, ?_⟩
  intro b y i j
  have card : Fintype.card (Word b) = 2^b := by
    rw [Fintype.card_congr (Binary.wordEquiv b), Fintype.card_fin]
  have row (u : Rows (Graph.total b) 1) :
      (Binary.wordEquiv (Graph.total b) (u 0)).val =
      (Binary.rowsEquiv (Graph.total b) 1 u).val := by
    simp [Binary.rowsEquiv_val]
  dsimp only [f, size]
  rw [Fraction.rat_over _ _ (by positivity), Fraction.rat_sum, Rat.cast_div, Rat.cast_sum,
    Rat.cast_natCast, div_eq_mul_inv, mul_comm, ← (Binary.wordEquiv b).sum_comp]
  simp only [Graph.payloadProjector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    row i, row j, card, payloadTerm_val]

end Noncomputability.Layout
end
end

/- Noncomputability.AtomProgram -/
section
/-! # Uniform entries for the two local payload measurements -/

namespace Noncomputability
open Layout Sharing Sampling.Pivot.ReportDraw
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A : Type} [Primcodable A] {q : I → A} {b : I → ℕ}

theorem ComputedOn.pair_size {X Y : I → Type} {e : ∀ i, Numbering (X i)}
    {f : ∀ i, Numbering (Y i)}
    (h : ComputedOn q (fun i => (e i).size)) (k : ComputedOn q (fun i => (f i).size)) :
    ComputedOn q (fun i => ((e i).pair (f i)).size) := by
  exact h.comp₂ k Primrec.nat_mul.to_comp

theorem ComputedOn.array_size {X : I → Type} {e : ∀ i, Numbering (X i)} {n : I → ℕ}
    (h : ComputedOn q (fun i => (e i).size)) (k : ComputedOn q n) :
    ComputedOn q (fun i => (Numbering.array (n i) (e i)).size) := by
  exact h.comp₂ k Binary.pow_rec.to_comp

theorem ComputedOn.word_size (h : ComputedOn q b) :
    ComputedOn q (fun i => (Numbering.word (b i)).size) := by
  exact (ComputedOn.const q 2).comp₂ h Binary.pow_rec.to_comp

theorem ComputedOn.total_bits (h : ComputedOn q b) :
    ComputedOn q (fun i => Graph.total (b i)) := by
  exact h.comp (Layout.total_rec Primrec.id).to_comp

theorem ComputedOn.atom_size (h : ComputedOn q b) :
    ComputedOn q (fun i => (atomNumber (b i)).size) := by
  exact h.total_bits.word_size

theorem payload_on (hb : ComputedOn q b)
    (z : ∀ i, Word (b i)) (x y : ∀ i, Atom (b i))
    (hz : ComputedOn q (fun i => (Numbering.word (b i)).index (z i)))
    (hx : ComputedOn q (fun i => (atomNumber (b i)).index (x i)))
    (hy : ComputedOn q (fun i => (atomNumber (b i)).index (y i))) :
    EntryOn q (fun i => Graph.payloadProjector (L (b i)) (W (b i)) (z i) (x i) (y i)) := by
  obtain ⟨E,hE,eq⟩ := Layout.payload_entry_program
  have h := (hb.pair (hz.pair (hx.pair hy))).comp hE.to_comp
  exact h.entry.of_eq fun i => (eq _ (z i) (x i) (y i)).symm

theorem atom_effect_entry (hb : ComputedOn q b) (C : ∀ i, Ports (b i))
    (hL : ∀ i, (C i).control = L (b i)) (hW : ∀ i, (C i).helper = W (b i))
    (z : ∀ i, Symbols (b i)) (x y : ∀ i, Pair (b i))
    (hz : ComputedOn q (fun i => (symbolNumber (b i)).index (z i)))
    (hx : ComputedOn q (fun i => (pairNumber (b i)).index (x i)))
    (hy : ComputedOn q (fun i => (pairNumber (b i)).index (y i))) :
    EntryOn q (fun i => atomEffect (C i) (z i) (x i) (y i)) := by
  unfold symbolNumber at hz
  unfold pairNumber at hx hy
  have hw := hb.word_size
  have ha := hb.atom_size
  have left := payload_on hb (fun i => (z i).1) (fun i => (x i).1) (fun i => (y i).1)
    (hz.left hw) (hx.left ha) (hy.left ha)
  have right := payload_on hb (fun i => (z i).2) (fun i => (x i).2) (fun i => (y i).2)
    (hz.right hw) (hx.right ha) (hy.right ha)
  refine (left.mul right).of_eq fun i => ?_
  rw [atomEffect, hL, hW]
  rfl

end Noncomputability
end

/- Noncomputability.SiteSize -/
section
/-! # Effective dimensions of the numbered input and comparison output -/

namespace Noncomputability
open Nat.Partrec Sampling.Pivot Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

open Primrec Switching Sharing

private theorem word_card : Primrec (fun b => Fintype.card (Word b)) := by
  refine (Binary.pow_rec.comp (const (Fintype.card (ZMod 2))) Primrec.id).of_eq fun b => ?_
  simp only [id_eq, Word, Fintype.card_fun, Fintype.card_fin]

private theorem pair_card : Primrec (fun b => Fintype.card (Pair b)) := by
  have atom : Primrec (fun b => Fintype.card (Atom b)) := by
    refine (word_card.comp (Layout.total_rec Primrec.id)).of_eq fun b => ?_
    simp only [id_eq, Atom, Survival.Rows, Fintype.card_fun, Fintype.card_fin, pow_one]
  exact (nat_mul.comp atom atom).of_eq fun b => (Fintype.card_prod (Atom b) (Atom b)).symm

private theorem trial_card : Primrec (fun b => Fintype.card (PortTrial b)) := by
  let component := nat_mul.comp (const 2) (nat_mul.comp (const 2) hashCard_rec)
  refine (nat_mul.comp (nat_mul.comp (const (Fintype.card (Finset Graph.Site))) component)
    (const (2*2))).of_eq ?_
  intro b
  simp only [PortTrial, Fintype.card_prod, Fintype.card_bool]

private theorem decision_card :
    Primrec (fun k => Fintype.card (BellDraw.Decision k)) := by
  refine (nat_mul.comp (const 2)
    (nat_mul.comp (const 2) (nat_add.comp Primrec.id (const 1)))).of_eq ?_
  intro k
  simp only [id_eq, BellDraw.Decision, Fintype.card_prod, Fintype.card_bool, Fintype.card_option,
    Fintype.card_fin]

private theorem fine_port_card : Primrec₂ fun b k => Fintype.card (FinePort b k) := by
  let dec := nat_mul.comp decision_card decision_card
  let extra := nat_mul.comp (nat_mul.comp (const 3) Graph.flagCard_rec) (const 2)
  let aux := nat_mul.comp hashCard_rec extra
  refine (nat_mul.comp (trial_card.comp (fst (β := ℕ)))
    (nat_mul.comp (dec.comp snd) (aux.comp fst))).to₂.of_eq ?_
  intro b k
  simp only [FinePort, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

private theorem report_card : Primrec₂ fun b k => Fintype.card (PortReports b k) := by
  let item := nat_mul.comp word_card (word_card.comp (nat_div.comp Primrec.id (const 2)))
  let row := Binary.pow_rec.comp (item.comp (fst (β := ℕ))) snd
  refine (nat_mul.comp row row).to₂.of_eq ?_
  intro b k
  simp only [id_eq, PortRows, PortReports, PortData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

theorem Sampling.Pivot.ReportDraw.siteInputCard_rec :
    Primrec₂ fun b k => Fintype.card (SiteInput b k) := by
  refine (Binary.pow_rec.comp (pair_card.comp fst) snd).to₂.of_eq ?_
  intro b k
  simp only [SiteInput, Fintype.card_fun, Fintype.card_fin]

theorem Sampling.Pivot.ReportDraw.fineSiteCard_rec :
    Primrec₂ fun b k => Fintype.card (FineSite b k) := by
  refine (Binary.pow_rec.comp (fine_port_card.comp fst snd) snd).to₂.of_eq ?_
  intro b k
  simp only [FineSite, Fintype.card_fun, Fintype.card_fin]

theorem Sampling.Pivot.ReportDraw.siteRecordCard_rec :
    Primrec₂ fun b k => Fintype.card (SiteRecord b k) := by
  let diffs := Binary.pow_rec.comp (word_card.comp fst) (nat_mul.comp snd snd)
  let strings := Binary.pow_rec.comp (word_card.comp fst) (nat_mul.comp snd (const 2))
  let prepared := nat_mul.comp strings (nat_mul.comp diffs (report_card.comp fst snd))
  refine (nat_mul.comp prepared (siteInputCard_rec.comp fst snd)).to₂.of_eq ?_
  intro b k
  simp only [SiteRecord, SiteInput, Prepared, Strings, Slot, Repair.Port, PermutationTest.Site,
    FinalRecord, Differences, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.zero_add, one_mul]

theorem StageGraphs.bitsAt_comp {T : Code → PermutationTest} (a : StageGraphs T) :
    Computable a.bitsAt := by
  exact Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Binary.pow_rec.to_comp.comp a.scale_comp (Computable.const 40))

theorem StageGraphs.comparison_dim {T : Code → PermutationTest} (a : StageGraphs T) :
    Computable (fun i : Stage =>
      Fintype.card (FineSite (a.bitsAt i) (a.k i.1) × SiteRecord (a.bitsAt i) (a.k i.1))) := by
  have k := a.size_comp.comp (Computable.fst (β := ℕ))
  exact (Primrec.nat_mul.to_comp.comp (fineSiteCard_rec.to_comp.comp a.bitsAt_comp k)
    (siteRecordCard_rec.to_comp.comp a.bitsAt_comp k)).of_eq fun i =>
      (Fintype.card_prod (FineSite (a.bitsAt i) (a.k i.1)) (SiteRecord (a.bitsAt i) (a.k i.1))).symm

theorem StageGraphs.input_dim {T : Code → PermutationTest} (a : StageGraphs T) :
    Computable (fun i : Stage => Fintype.card (a.inputAt i)) := by
  exact siteInputCard_rec.to_comp.comp a.bitsAt_comp (a.size_comp.comp Computable.fst)

end Noncomputability
end


