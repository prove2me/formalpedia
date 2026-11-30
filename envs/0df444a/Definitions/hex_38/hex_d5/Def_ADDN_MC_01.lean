-- Prove2me | Definitions.hex_38.hex_d5.Def_ADDN_MC_01
-- name    : ADDN_MC_01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:02:37.233436+00:00
-- url     : https://prove2.me/theorems/38d5e5fe-3bae-5922-89da-cc6be214658b
-- title:
--   ADDN library part MC-1
-- statement:
--   Part 1 of the linear chain `MC` (continuing chain `LB`) of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `DirectedCountingFormalization.StrongConnectivityCheck`, `DirectedCountingFormalization.CertificateArithmetic`, `DirectedCountingFormalization.CertificateBridge`, `DirectedCountingFormalization.CrossExecutionMatrix`, `DirectedCountingFormalization.CrossExecutionPotential`, `DirectedCountingFormalization.BranchingPrefixCertificate`, `DirectedCountingFormalization.LocalBranchingPrefixBridge`, `DirectedCountingFormalization.BranchAwarePrefixCheck`, `DirectedCountingFormalization.LastNonbranchRecognizer`, `DirectedCountingFormalization.MatrixUniqueness`, `DirectedCountingFormalization.ExactAnchorSolver`, `DirectedCountingFormalization.VerifiedGaussianAnchorSolver`, `DirectedCountingFormalization.GaussianGeneratorCompleteness`, `Counting.StoredGaussian`, `Counting.Executable`, `Counting.MachineModel`, `Counting.EncodingBinary`, `Counting.StackMachine`, `Counting.StackComposition`, `Counting.StackLoop`, `Counting.StackRoutineSemantics`, `Counting.StackRoutineBasic`, `Counting.StackRoutineFixedPrefix`, `Counting.StackEncodingBranch`, `Counting.StackListPrograms`, `Counting.StackUnaryLength`, `Counting.MachineBinary`, `Counting.StackUnaryBinary`, `Counting.StackDagIncrement`, `Counting.StackProtocolScheduleArithmetic`, `Counting.StackProtocolScheduleSpec`, `Counting.ComplexityModel`, `Counting.MachineArithmeticClean`, `Counting.MachineArithmeticCompare`, `Counting.StackBinaryCompareBits`, `Counting.StackRoutineLists`, `Counting.StackBinaryCompare`, `Counting.StackBinaryCompareRoutine`, `Counting.StackBinaryComparePreserving`, `Counting.MachineTapeBounds`, `Counting.StackTape`, `Counting.MachineFiniteControl`, `Counting.MachineStackShift`, `Counting.MachineStackDelete`, `Counting.MachineStackScan`, `Counting.StackCompiler`, `Counting.StackCompilerScan`, `Counting.StackCompilerPush`, `Counting.StackCompilerPop`, `Counting.StackCompilerSimulation`, `Counting.StackCompilerInitialization`, `Counting.MachineStackBootstrap`, `Counting.MachineComposition`, `Counting.StackCompilerBoot`, `Counting.StackCompilerOutput` in dependency order, each wrapped in its own section; it imports only the previous part.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_1e.hex_1e.Def_ADDN_LB_02

section
namespace DirectedCounting
def reachStepBool {m : Nat} (r : Fin m -> Fin m -> Bool)
    (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ Finset.univ.filter (fun v =>
    ∃ u, u ∈ S ∧ r u v = true)
theorem mem_reachStepBool_iff {m : Nat}
    (r : Fin m → Fin m → Bool) (S : Finset (Fin m)) (v : Fin m) :
    v ∈ reachStepBool r S ↔
      v ∈ S ∨ ∃ u, u ∈ S ∧ r u v = true := by
  simp [reachStepBool]
theorem subset_reachStepBool {m : Nat}
    (r : Fin m → Fin m → Bool) (S : Finset (Fin m)) :
    S ⊆ reachStepBool r S := by
  intro v hv
  exact (mem_reachStepBool_iff r S v).2 (Or.inl hv)
def reachableFinset {m : Nat} (r : Fin m → Fin m → Bool)
    (source : Fin m) : Nat → Finset (Fin m)
  | 0 => {source}
  | k + 1 => reachStepBool r (reachableFinset r source k)
theorem reachableFinset_subset_succ {m : Nat}
    (r : Fin m → Fin m → Bool) (source : Fin m) (k : Nat) :
    reachableFinset r source k ⊆ reachableFinset r source (k + 1) := by
  simpa only [reachableFinset] using
    subset_reachStepBool r (reachableFinset r source k)
theorem reachableFinset_mono {m : Nat}
    (r : Fin m → Fin m → Bool) (source : Fin m)
    {k l : Nat} (hkl : k ≤ l) :
    reachableFinset r source k ⊆ reachableFinset r source l := by
  induction hkl with
  | refl => exact fun _ hx => hx
  | @step l hkl ih =>
      exact ih.trans (reachableFinset_subset_succ r source l)
theorem mem_reachableFinset_reachable {m : Nat}
    (r : Fin m → Fin m → Bool) (source : Fin m) :
    ∀ k v, v ∈ reachableFinset r source k →
      Relation.ReflTransGen (fun i j => r i j = true) source v := by
  intro k
  induction k with
  | zero =>
      intro v hv
      have : v = source := by simpa [reachableFinset] using hv
      subst v
      exact Relation.ReflTransGen.refl
  | succ k ih =>
      intro v hv
      rw [reachableFinset, mem_reachStepBool_iff] at hv
      rcases hv with hv | ⟨u, hu, huv⟩
      · exact ih v hv
      · exact Relation.ReflTransGen.tail (ih u hu) huv
def strongConnectivityCheck {m : Nat} (r : Fin m → Fin m → Bool) : Bool :=
  decide (∀ source : Fin m,
    reachableFinset r source m = Finset.univ)
theorem strongConnectivityCheck_sound {m : Nat}
    (r : Fin m → Fin m → Bool)
    (hcheck : strongConnectivityCheck r = true) :
    StronglyConnected (fun i j : Fin m => r i j = true) := by
  have hall : ∀ source : Fin m,
      reachableFinset r source m = Finset.univ := by
    exact of_decide_eq_true (by simpa [strongConnectivityCheck] using hcheck)
  intro i j
  apply mem_reachableFinset_reachable r i m j
  rw [hall i]
  simp
theorem reachableFinset_nonempty {m : Nat}
    (r : Fin m → Fin m → Bool) (source : Fin m) (k : Nat) :
    (reachableFinset r source k).Nonempty := by
  refine ⟨source, reachableFinset_mono r source (Nat.zero_le k) ?_⟩
  simp [reachableFinset]
theorem card_reachStepBool_lt_of_stronglyConnected {m : Nat}
    (r : Fin m → Fin m → Bool)
    (hsc : StronglyConnected (fun i j : Fin m => r i j = true))
    (S : Finset (Fin m)) (hne : S ≠ Finset.univ)
    (hS : S.Nonempty) :
    S.card < (reachStepBool r S).card := by
  have hproper : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hne
    apply Finset.eq_univ_of_forall
    exact h
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hproper
  obtain ⟨a, b, ha, hb, hab⟩ :=
    exists_edge_leaving hsc ⟨u, hu⟩ ⟨v, hv⟩
  have hbStep : b ∈ reachStepBool r S :=
    (mem_reachStepBool_iff r S b).2 (Or.inr ⟨a, ha, hab⟩)
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff]
  refine ⟨b, hb, ?_⟩
  intro x hx
  rw [Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · exact hbStep
  · exact subset_reachStepBool r S hx
theorem reachableFinset_eq_univ_of_stronglyConnected {m : Nat}
    (r : Fin m → Fin m → Bool)
    (hsc : StronglyConnected (fun i j : Fin m => r i j = true))
    (source : Fin m) :
    reachableFinset r source m = Finset.univ := by
  by_contra hfinal
  have hproper : ∀ k, k ≤ m →
      reachableFinset r source k ≠ Finset.univ := by
    intro k hkm hk
    apply hfinal
    apply Finset.eq_univ_of_forall
    intro v
    exact reachableFinset_mono r source hkm (by simp [hk])
  have hlower : ∀ k, k ≤ m →
      k + 1 ≤ (reachableFinset r source k).card := by
    intro k hkm
    induction k with
    | zero =>
        simp [reachableFinset]
    | succ k ih =>
        have hkm' : k ≤ m := Nat.le_trans (Nat.le_succ k) hkm
        have hgrow :
            (reachableFinset r source k).card <
              (reachableFinset r source (k + 1)).card := by
          simpa only [reachableFinset] using
            card_reachStepBool_lt_of_stronglyConnected r hsc
              (reachableFinset r source k) (hproper k hkm')
              (reachableFinset_nonempty r source k)
        have hbase := ih hkm'
        omega
  have htooLarge := hlower m (Nat.le_refl m)
  have hbound := Finset.card_le_univ (reachableFinset r source m)
  simp only [Fintype.card_fin] at hbound
  omega
theorem strongConnectivityCheck_complete {m : Nat}
    (r : Fin m → Fin m → Bool)
    (hsc : StronglyConnected (fun i j : Fin m => r i j = true)) :
    strongConnectivityCheck r = true := by
  apply decide_eq_true
  intro source
  exact reachableFinset_eq_univ_of_stronglyConnected r hsc source
theorem strongConnectivityCheck_eq_true_iff {m : Nat}
    (r : Fin m → Fin m → Bool) :
    strongConnectivityCheck r = true ↔
      StronglyConnected (fun i j : Fin m => r i j = true) :=
  ⟨strongConnectivityCheck_sound r,
    strongConnectivityCheck_complete r⟩
def looplessCheck {m : Nat} (r : Fin m → Fin m → Bool) : Bool :=
  decide (∀ i : Fin m, r i i = false)
theorem looplessCheck_eq_true_iff {m : Nat}
    (r : Fin m → Fin m → Bool) :
    looplessCheck r = true ↔ ∀ i : Fin m, r i i = false := by
  simp [looplessCheck]
def admissibleRoundCheck {m : Nat} (r : Fin m → Fin m → Bool) : Bool :=
  looplessCheck r && strongConnectivityCheck r
theorem admissibleRoundCheck_eq_true_iff {m : Nat}
    (r : Fin m → Fin m → Bool) :
    admissibleRoundCheck r = true ↔
      (∀ i : Fin m, r i i = false) ∧
        StronglyConnected (fun i j : Fin m => r i j = true) := by
  simp [admissibleRoundCheck, looplessCheck_eq_true_iff,
    strongConnectivityCheck_eq_true_iff]
abbrev BoolGraphPrefix (m rounds : Nat) :=
  Fin rounds → Fin m → Fin m → Bool
def admissiblePrefixCheck {m rounds : Nat}
    (G : BoolGraphPrefix m rounds) : Bool :=
  decide (∀ t : Fin rounds, admissibleRoundCheck (G t) = true)
theorem admissiblePrefixCheck_eq_true_iff {m rounds : Nat}
    (G : BoolGraphPrefix m rounds) :
    admissiblePrefixCheck G = true ↔
      ∀ t : Fin rounds,
        (∀ i : Fin m, G t i i = false) ∧
          StronglyConnected (fun i j : Fin m => G t i j = true) := by
  simp [admissiblePrefixCheck, admissibleRoundCheck_eq_true_iff]
def admissiblePrefixes (m rounds : Nat) :
    Finset (BoolGraphPrefix m rounds) :=
  Finset.univ.filter fun G => admissiblePrefixCheck G = true
theorem mem_admissiblePrefixes_iff {m rounds : Nat}
    (G : BoolGraphPrefix m rounds) :
    G ∈ admissiblePrefixes m rounds ↔
      ∀ t : Fin rounds,
        (∀ i : Fin m, G t i i = false) ∧
          StronglyConnected (fun i j : Fin m => G t i j = true) := by
  simp [admissiblePrefixes, admissiblePrefixCheck_eq_true_iff]
end DirectedCounting
end
section
namespace DirectedCounting
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | q + 1, f => sumN q f + f q
@[simp] theorem sumN_zero (f : Nat → Nat) : sumN 0 f = 0 := rfl
@[simp] theorem sumN_succ (q : Nat) (f : Nat → Nat) :
    sumN (q + 1) f = sumN q f + f q := rfl
theorem sumN_congr {q : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < q → f i = g i) :
    sumN q f = sumN q g := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [sumN_succ]
      rw [ih (fun i hi => h i (by omega))]
      rw [h q (by omega)]
theorem sumN_mono {q : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < q → f i ≤ g i) :
    sumN q f ≤ sumN q g := by
  induction q with
  | zero => simp
  | succ q ih =>
      simp only [sumN_succ]
      have h₁ := ih (fun i hi => h i (by omega))
      have h₂ := h q (by omega)
      omega
theorem sumN_lt_of_mono_of_lt {q : Nat} {f g : Nat → Nat}
    (hmono : ∀ i, i < q → f i ≤ g i)
    (k : Nat) (hk : k < q) (hlt : f k < g k) :
    sumN q f < sumN q g := by
  induction q with
  | zero => omega
  | succ q ih =>
      simp only [sumN_succ]
      by_cases hlast : k = q
      · subst k
        have hp := sumN_mono (q := q)
          (fun i hi => hmono i (by omega))
        have hq := hmono q (by omega)
        omega
      · have hkq : k < q := by omega
        have hp := ih
          (fun i hi => hmono i (by omega)) hkq
        have hq := hmono q (by omega)
        omega
theorem term_le_sumN {q : Nat} (f : Nat → Nat) {i : Nat} (hi : i < q) :
    f i ≤ sumN q f := by
  induction q with
  | zero => omega
  | succ q ih =>
      simp only [sumN_succ]
      by_cases hlast : i = q
      · subst i
        omega
      · have hiq : i < q := by omega
        have hp := ih hiq
        omega
theorem q_le_sumN_of_pos {q : Nat} {f : Nat → Nat}
    (hpos : ∀ i, i < q → 0 < f i) :
    q ≤ sumN q f := by
  induction q with
  | zero => simp
  | succ q ih =>
      simp only [sumN_succ]
      have hp := ih (fun i hi => hpos i (by omega))
      have hq := hpos q (by omega)
      omega
def IsMinRatio (q : Nat) (z y : Nat → Nat) (i : Nat) : Prop :=
  i < q ∧ ∀ j, j < q → z i * y j ≤ z j * y i
theorem minRatio_le_candidate
    {q : Nat} {z y : Nat → Nat} {i leader : Nat}
    (hmin : IsMinRatio q z y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : z leader = 1) :
    z i ≤ y i := by
  have h := hmin.2 leader hleader
  simp [hyLeader, hzLeader] at h
  exact h
theorem minRatio_transfer
    {q : Nat} {z y : Nat → Nat} {base i : Nat}
    (hbase : IsMinRatio q z y base)
    (hi : i < q)
    (hiSame : z base * y i = z i * y base)
    (hyBase : 0 < y base) :
    IsMinRatio q z y i := by
  refine ⟨hi, ?_⟩
  intro k hk
  have hs := Nat.mul_le_mul_right (y i) (hbase.2 k hk)
  have hs' : (z i * y k) * y base ≤ (z k * y i) * y base := by
    calc
      (z i * y k) * y base = (z i * y base) * y k := by ac_rfl
      _ = (z base * y i) * y k := by rw [hiSame]
      _ = (z base * y k) * y i := by ac_rfl
      _ ≤ (z k * y base) * y i := hs
      _ = (z k * y i) * y base := by
        ac_rfl
  apply Nat.le_of_mul_le_mul_left (c := y base)
  · simpa [Nat.mul_comm] using hs'
  · exact hyBase
theorem ratioEq_trans
    {z y : Nat → Nat} {base i j : Nat}
    (hiSame : z base * y i = z i * y base)
    (hijSame : z i * y j = z j * y i)
    (hyI : 0 < y i) :
    z base * y j = z j * y base := by
  apply Nat.eq_of_mul_eq_mul_left hyI
  calc
    y i * (z base * y j) = (z base * y i) * y j := by ac_rfl
    _ = (z i * y base) * y j := by rw [hiSame]
    _ = (z i * y j) * y base := by ac_rfl
    _ = (z j * y i) * y base := by rw [hijSame]
    _ = y i * (z j * y base) := by ac_rfl
theorem ratioLe_trans
    {z y : Nat → Nat} {i j k : Nat}
    (hij : z i * y j ≤ z j * y i)
    (hjk : z j * y k ≤ z k * y j)
    (hyJ : 0 < y j) :
    z i * y k ≤ z k * y i := by
  apply Nat.le_of_mul_le_mul_left (c := y j)
  · calc
      y j * (z i * y k) = (z i * y j) * y k := by ac_rfl
      _ ≤ (z j * y i) * y k := Nat.mul_le_mul_right (y k) hij
      _ = (z j * y k) * y i := by ac_rfl
      _ ≤ (z k * y j) * y i := Nat.mul_le_mul_right (y i) hjk
      _ = y j * (z k * y i) := by ac_rfl
  · exact hyJ
theorem exists_min_ratio
    {q : Nat} {z y : Nat → Nat}
    (hq : 0 < q)
    (hyPos : ∀ i, i < q → 0 < y i) :
    ∃ i, IsMinRatio q z y i := by
  induction q with
  | zero => omega
  | succ q ih =>
      by_cases hqZero : q = 0
      · subst q
        refine ⟨0, ⟨by omega, ?_⟩⟩
        intro j hj
        have hj0 : j = 0 := by omega
        subst j
        simp
      · have hqPos : 0 < q := by omega
        have hyPosOld : ∀ i, i < q → 0 < y i :=
          fun i hi => hyPos i (by omega)
        obtain ⟨i, hmin⟩ := ih hqPos hyPosOld
        by_cases hnew : z q * y i ≤ z i * y q
        · refine ⟨q, ⟨by omega, ?_⟩⟩
          intro k hk
          by_cases hkLast : k = q
          · subst k
            simp
          · have hkOld : k < q := by omega
            exact ratioLe_trans hnew (hmin.2 k hkOld)
              (hyPosOld i hmin.1)
        · refine ⟨i, ⟨Nat.lt_succ_of_lt hmin.1, ?_⟩⟩
          intro k hk
          by_cases hkLast : k = q
          · subst k
            exact Nat.le_of_lt (Nat.lt_of_not_ge hnew)
          · exact hmin.2 k (by omega)
def rowSum (q : Nat) (M : Nat → Nat → Nat)
    (x : Nat → Nat) (i : Nat) : Nat :=
  sumN q (fun j => M i j * x j)
def total (q : Nat) (z : Nat → Nat) : Nat := sumN q z
def BalancedRowSystem (q : Nat) (M : Nat → Nat → Nat)
    (d y : Nat → Nat) : Prop :=
  ∀ i, i < q → rowSum q M y i = d i * y i
def HasOutgoingCut (q : Nat) (M : Nat → Nat → Nat) : Prop :=
  ∀ Q : Nat → Prop,
    (∃ i, i < q ∧ Q i) →
    (∃ j, j < q ∧ ¬ Q j) →
    ∃ i j, i < q ∧ j < q ∧ Q i ∧ ¬ Q j ∧ 0 < M i j
theorem mul_sumN (c q : Nat) (f : Nat → Nat) :
    c * sumN q f = sumN q (fun i => c * f i) := by
  induction q with
  | zero => simp
  | succ q ih =>
      simp only [sumN_succ, Nat.mul_add, ih]
theorem minimum_ratio_loss_cross_multiplied
    {q candidate : Nat}
    {M : Nat → Nat → Nat} {d y old target : Nat → Nat}
    {leader : Nat}
    (hCandidate : candidate = sumN q y)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hLarge : candidate < total q target)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hMinExists : ∃ base, IsMinRatio q target y base)
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i) :
    ∃ i, IsMinRatio q target y i ∧ target i < old i := by
  obtain ⟨base, hbase⟩ := hMinExists
  let Q : Nat → Prop := fun k => target base * y k = target k * y base
  have hbaseQ : Q base := by
    simp [Q]
  have hproper : ∃ j, j < q ∧ ¬ Q j := by
    by_cases hex : ∃ j, j < q ∧ ¬ Q j
    · exact hex
    · exfalso
      have hallQ : ∀ j, j < q → Q j := by
        intro j hj
        by_cases hQj : Q j
        · exact hQj
        · exact False.elim (hex ⟨j, hj, hQj⟩)
      have hbaseLeader := hallQ leader hleader
      have hbaseEq : target base = y base := by
        simpa [Q, hyLeader, hzLeader] using hbaseLeader
      have hyBase : 0 < y base := hyPos base hbase.1
      have hzy : ∀ j, j < q → target j = y j := by
        intro j hj
        have he := hallQ j hj
        simp only [Q, hbaseEq] at he
        have he' : y j * y base = target j * y base := by
          simpa [Nat.mul_comm] using he
        exact (Nat.mul_right_cancel hyBase he').symm
      have hsumEq := sumN_congr hzy
      simp only [total] at hLarge
      rw [hsumEq, ← hCandidate] at hLarge
      omega
  obtain ⟨i, j, hi, hj, hiQ, hjQ, hMij⟩ :=
    hCut Q ⟨base, hbase.1, hbaseQ⟩ hproper
  have hyBase : 0 < y base := hyPos base hbase.1
  have hminI : IsMinRatio q target y i :=
    minRatio_transfer hbase hi hiQ hyBase
  have hcrossNe : ¬ target i * y j = target j * y i := by
    intro hij
    apply hjQ
    exact ratioEq_trans hiQ hij (hyPos i hi)
  have hcrossStrict : target i * y j < target j * y i :=
    Nat.lt_of_le_of_ne (hminI.2 j hj) hcrossNe
  have htermMono : ∀ k, k < q →
      target i * (M i k * y k) ≤ y i * (M i k * target k) := by
    intro k hk
    have hs := Nat.mul_le_mul_left (M i k) (hminI.2 k hk)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs
  have htermStrict :
      target i * (M i j * y j) < y i * (M i j * target j) := by
    have hs := Nat.mul_lt_mul_of_pos_left hcrossStrict hMij
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs
  have hsumStrict := sumN_lt_of_mono_of_lt htermMono j hj htermStrict
  have hweighted :
      target i * rowSum q M y i < y i * rowSum q M target i := by
    simpa [rowSum, mul_sumN, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hsumStrict
  have hemitsScaled :
      y i * (d i * target i) < y i * rowSum q M target i := by
    rw [hBalance i hi] at hweighted
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hweighted
  have hemits : d i * target i < rowSum q M target i :=
    Nat.lt_of_mul_lt_mul_left hemitsScaled
  have hdrop : target i < old i := by
    have hle := hMono i hi
    by_cases heq : old i = target i
    · have hdemand := hDemand i hi heq
      omega
    · omega
  exact ⟨i, hminI, hdrop⟩
theorem minimum_ratio_loss
    {q candidate : Nat}
    {M : Nat → Nat → Nat} {d y old target : Nat → Nat}
    {leader : Nat}
    (hCandidate : candidate = sumN q y)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hLarge : candidate < total q target)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i) :
    ∃ i, IsMinRatio q target y i ∧ target i < old i := by
  apply minimum_ratio_loss_cross_multiplied hCandidate hyPos hleader
    hyLeader hzLeader hLarge hMono hBalance hCut
  · exact exists_min_ratio (by omega) hyPos
  · exact hDemand
theorem normalized_subsolution_eq_on
    {q : Nat} {M : Nat → Nat → Nat} {d y b : Nat → Nat}
    {leader : Nat}
    (hyPos : ∀ i, i < q → 0 < y i)
    (hbPos : ∀ i, i < q → 0 < b i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hbLeader : b leader = 1)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hSub : ∀ i, i < q → rowSum q M b i ≤ d i * b i) :
    ∀ i, i < q → b i = y i := by
  have hqPos : 0 < q := by
    have hb := hbPos leader hleader
    omega
  obtain ⟨base, hbase⟩ := exists_min_ratio (z := b) (y := y)
    hqPos hyPos
  let Q : Nat → Prop := fun k => b base * y k = b k * y base
  have hbaseQ : Q base := by simp [Q]
  have hproperImpossible : ¬ (∃ j, j < q ∧ ¬ Q j) := by
    intro hproper
    obtain ⟨i, j, hi, hj, hiQ, hjQ, hMij⟩ :=
      hCut Q ⟨base, hbase.1, hbaseQ⟩ hproper
    have hminI : IsMinRatio q b y i :=
      minRatio_transfer hbase hi hiQ (hyPos base hbase.1)
    have hcrossNe : ¬ b i * y j = b j * y i := by
      intro hij
      apply hjQ
      exact ratioEq_trans hiQ hij (hyPos i hi)
    have hcrossStrict : b i * y j < b j * y i :=
      Nat.lt_of_le_of_ne (hminI.2 j hj) hcrossNe
    have htermMono : ∀ k, k < q →
        b i * (M i k * y k) ≤ y i * (M i k * b k) := by
      intro k hk
      have hs := Nat.mul_le_mul_left (M i k) (hminI.2 k hk)
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs
    have htermStrict :
        b i * (M i j * y j) < y i * (M i j * b j) := by
      have hs := Nat.mul_lt_mul_of_pos_left hcrossStrict hMij
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs
    have hsumStrict := sumN_lt_of_mono_of_lt htermMono j hj htermStrict
    have hweighted :
        b i * rowSum q M y i < y i * rowSum q M b i := by
      simpa [rowSum, mul_sumN, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using hsumStrict
    have hemitsScaled :
        y i * (d i * b i) < y i * rowSum q M b i := by
      rw [hBalance i hi] at hweighted
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hweighted
    have hemits : d i * b i < rowSum q M b i :=
      Nat.lt_of_mul_lt_mul_left hemitsScaled
    have hsub := hSub i hi
    omega
  have hallQ : ∀ j, j < q → Q j := by
    intro j hj
    by_cases hQj : Q j
    · exact hQj
    · exact False.elim (hproperImpossible ⟨j, hj, hQj⟩)
  have hbaseLeader := hallQ leader hleader
  have hbaseEq : b base = y base := by
    simpa [Q, hyLeader, hbLeader] using hbaseLeader
  have hyBase : 0 < y base := hyPos base hbase.1
  intro j hj
  have he := hallQ j hj
  simp only [Q, hbaseEq] at he
  have he' : y j * y base = b j * y base := by
    simpa [Nat.mul_comm] using he
  exact (Nat.mul_right_cancel hyBase he').symm
theorem clean_transition_counts
    {q candidate actual : Nat}
    {M : Nat → Nat → Nat} {d y b : Nat → Nat} {leader : Nat}
    {NoOutgoing : Prop}
    (hCandidate : candidate = sumN q y)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hbPos : ∀ i, i < q → 0 < b i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hbLeader : b leader = 1)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hSub : ∀ i, i < q → rowSum q M b i ≤ d i * b i)
    (hSaturationNoOutgoing :
      (∀ i, i < q → rowSum q M b i = d i * b i) → NoOutgoing)
    (hClosedUnionIsNetwork : NoOutgoing → actual = total q b) :
    actual = candidate := by
  have hbEq : ∀ i, i < q → b i = y i :=
    normalized_subsolution_eq_on hyPos hbPos hleader hyLeader hbLeader
      hBalance hCut hSub
  have hSaturated : ∀ i, i < q → rowSum q M b i = d i * b i := by
    intro i hi
    calc
      rowSum q M b i = rowSum q M y i := by
        apply sumN_congr
        intro j hj
        rw [hbEq j hj]
      _ = d i * y i := hBalance i hi
      _ = d i * b i := by rw [hbEq i hi]
  have hNoOutgoing := hSaturationNoOutgoing hSaturated
  have hActual := hClosedUnionIsNetwork hNoOutgoing
  have hTotalEq : total q b = sumN q y := by
    apply sumN_congr
    exact hbEq
  rw [hActual, hTotalEq, ← hCandidate]
def potential (q : Nat) (y z : Nat → Nat) : Nat :=
  sumN q (fun i => y i + 1 - z i)
theorem potential_mono {q : Nat} {y old new : Nat → Nat}
    (hmono : ∀ i, i < q → new i ≤ old i) :
    potential q y old ≤ potential q y new := by
  apply sumN_mono
  intro i hi
  exact Nat.sub_le_sub_left (hmono i hi) (y i + 1)
theorem potential_strict_of_min_loss
    {q : Nat} {y old new : Nat → Nat} {i : Nat}
    (hmono : ∀ j, j < q → new j ≤ old j)
    (hi : i < q)
    (hbelow : new i ≤ y i)
    (hloss : new i < old i) :
    potential q y old < potential q y new := by
  apply sumN_lt_of_mono_of_lt
      (fun j hj => Nat.sub_le_sub_left (hmono j hj) (y j + 1)) i hi
  exact Nat.sub_lt_sub_left (by omega) hloss
theorem potential_le_candidate
    {q : Nat} {y z : Nat → Nat}
    (hzPos : ∀ i, i < q → 0 < z i) :
    potential q y z ≤ sumN q y := by
  apply sumN_mono
  intro i hi
  have hp := hzPos i hi
  omega
theorem one_le_potential_of_leader
    {q : Nat} {y z : Nat → Nat} {leader : Nat}
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : z leader = 1) :
    1 ≤ potential q y z := by
  have ht := term_le_sumN (fun i => y i + 1 - z i) hleader
  simp [hyLeader, hzLeader] at ht
  exact ht
def Large (q candidate : Nat) (z : Nat → Nat) : Prop :=
  candidate < total q z
def LargeTargetLoss (q R candidate : Nat)
    (y : Nat → Nat) (z : Nat → Nat → Nat) : Prop :=
  ∀ h, h < R → Large q candidate (z (h + 1)) →
    ∃ i, IsMinRatio q (z (h + 1)) y i ∧ z (h + 1) i < z h i
theorem largeTargetLoss_of_matrix_conditions
    {q R candidate : Nat}
    {M : Nat → Nat → Nat → Nat} {d : Nat → Nat → Nat}
    {y : Nat → Nat} {z : Nat → Nat → Nat} {leader : Nat}
    (hCandidate : candidate = sumN q y)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : ∀ h, h ≤ R → z h leader = 1)
    (hMono : ∀ h, h < R → ∀ i, i < q → z (h + 1) i ≤ z h i)
    (hBalance : ∀ h, h < R → BalancedRowSystem q (M h) (d h) y)
    (hCut : ∀ h, h < R → HasOutgoingCut q (M h))
    (hDemand : ∀ h, h < R → ∀ i, i < q → z h i = z (h + 1) i →
      rowSum q (M h) (z (h + 1)) i ≤ d h i * z (h + 1) i) :
    LargeTargetLoss q R candidate y z := by
  intro h hh hlarge
  exact minimum_ratio_loss hCandidate hyPos hleader hyLeader
    (hzLeader (h + 1) (by omega)) hlarge (hMono h hh)
    (hBalance h hh) (hCut h hh) (hDemand h hh)
theorem potential_strict_of_large
    {q R candidate : Nat} {y : Nat → Nat}
    {z : Nat → Nat → Nat} {leader h : Nat}
    (hLoss : LargeTargetLoss q R candidate y z)
    (hh : h < R)
    (hlarge : Large q candidate (z (h + 1)))
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : z (h + 1) leader = 1)
    (hmono : ∀ i, i < q → z (h + 1) i ≤ z h i) :
    potential q y (z h) < potential q y (z (h + 1)) := by
  obtain ⟨i, hmin, hdrop⟩ := hLoss h hh hlarge
  exact potential_strict_of_min_loss hmono hmin.1
    (minRatio_le_candidate hmin hleader hyLeader hzLeader) hdrop
theorem add_le_after_strict_steps
    (P : Nat → Nat) (a k : Nat)
    (hstep : ∀ t, t < k → P (a + t) < P (a + t + 1)) :
    P a + k ≤ P (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hp := ih (fun t ht => hstep t (by omega))
      have hs := hstep k (by omega)
      have hs' : P (a + k) < P (a + (k + 1)) := by
        simpa [Nat.add_assoc] using hs
      omega
theorem bounded_frontier
    {q R candidate a : Nat} {y : Nat → Nat}
    {z : Nat → Nat → Nat} {leader : Nat}
    (hCandidate : candidate = sumN q y)
    (horizon : a + candidate ≤ R)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : ∀ h, h ≤ R → z h leader = 1)
    (hzPos : ∀ h, h ≤ R → ∀ i, i < q → 0 < z h i)
    (hTimeMono : ∀ h k, h ≤ k → k ≤ R → ∀ i, i < q → z k i ≤ z h i)
    (hLoss : LargeTargetLoss q R candidate y z) :
    total q (z (a + candidate)) ≤ candidate := by
  by_cases hgoal : total q (z (a + candidate)) ≤ candidate
  · exact hgoal
  · exfalso
    have hfinalLarge : Large q candidate (z (a + candidate)) := by
      simp only [Large]
      omega
    have hallStrict : ∀ t, t < candidate →
        potential q y (z (a + t)) < potential q y (z (a + t + 1)) := by
      intro t ht
      have htargetLe : a + t + 1 ≤ a + candidate := by omega
      have htargetBound : a + t + 1 ≤ R := by omega
      have hsumMono : total q (z (a + candidate)) ≤
          total q (z (a + t + 1)) := by
        apply sumN_mono
        exact hTimeMono (a + t + 1) (a + candidate)
          htargetLe horizon
      have hlarge : Large q candidate (z (a + t + 1)) := by
        simp only [Large] at hfinalLarge ⊢
        omega
      have hround : a + t < R := by omega
      have hcoordMono : ∀ i, i < q →
          z (a + t + 1) i ≤ z (a + t) i :=
        hTimeMono (a + t) (a + t + 1) (by omega) htargetBound
      exact potential_strict_of_large hLoss hround hlarge hleader hyLeader
        (hzLeader (a + t + 1) htargetBound) hcoordMono
    have hchain := add_le_after_strict_steps
      (fun h => potential q y (z h)) a candidate hallStrict
    have hlower := one_le_potential_of_leader hleader hyLeader
      (hzLeader a (by omega))
    have hupper := potential_le_candidate (y := y)
      (hzPos (a + candidate) horizon)
    rw [← hCandidate] at hupper
    omega
def DirtyLoses (q R : Nat) (z : Nat → Nat → Nat)
    (clean : Nat → Prop) : Prop :=
  ∀ h, h < R → ¬ clean h → total q (z (h + 1)) < total q (z h)
theorem descent_add_le_after_dirty_steps
    (P : Nat → Nat) (clean : Nat → Prop) (r k : Nat)
    (hdirty : ∀ t, t < k → ¬ clean (r + t))
    (hloss : ∀ t, t < k → P (r + t + 1) < P (r + t)) :
    P (r + k) + k ≤ P r := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hp := ih
        (fun t ht => hdirty t (by omega))
        (fun t ht => hloss t (by omega))
      have hs := hloss k (by omega)
      have hs' : P (r + (k + 1)) < P (r + k) := by
        simpa [Nat.add_assoc] using hs
      omega
theorem clean_exists_after_bounded_frontier
    {q R B r : Nat} {z : Nat → Nat → Nat} {clean : Nat → Prop}
    (hwindow : r + (B - q + 1) ≤ R)
    (hstart : total q (z r) ≤ B)
    (hzPos : ∀ h, h ≤ R → ∀ i, i < q → 0 < z h i)
    (hDirtyLoss : DirtyLoses q R z clean) :
    ∃ t, t < B - q + 1 ∧ clean (r + t) := by
  have hqStart : q ≤ total q (z r) :=
    q_le_sumN_of_pos (hzPos r (by omega))
  have hqB : q ≤ B := Nat.le_trans hqStart hstart
  by_cases hex : ∃ t, t < B - q + 1 ∧ clean (r + t)
  · exact hex
  · exfalso
    have hnone := hex
    have hallDirty : ∀ t, t < B - q + 1 → ¬ clean (r + t) := by
      intro t ht hc
      exact hnone ⟨t, ht, hc⟩
    have hallLoss : ∀ t, t < B - q + 1 →
        total q (z (r + t + 1)) < total q (z (r + t)) := by
      intro t ht
      apply hDirtyLoss (r + t)
      · omega
      · exact hallDirty t ht
    have hdescent := descent_add_le_after_dirty_steps
      (fun h => total q (z h)) clean r (B - q + 1) hallDirty hallLoss
    have hqEnd : q ≤ total q (z (r + (B - q + 1))) :=
      q_le_sumN_of_pos (hzPos _ hwindow)
    omega
theorem clean_exists_in_certificate
    {q R candidate : Nat} {y : Nat → Nat}
    {z : Nat → Nat → Nat} {leader : Nat} {clean : Nat → Prop}
    (hCandidate : candidate = sumN q y)
    (hLength : 2 * candidate - q + 1 ≤ R)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : ∀ h, h ≤ R → z h leader = 1)
    (hzPos : ∀ h, h ≤ R → ∀ i, i < q → 0 < z h i)
    (hTimeMono : ∀ h k, h ≤ k → k ≤ R → ∀ i, i < q → z k i ≤ z h i)
    (hLargeLoss : LargeTargetLoss q R candidate y z)
    (hDirtyLoss : DirtyLoses q R z clean) :
    ∃ t, t < candidate - q + 1 ∧ clean (candidate + t) := by
  have hqCandidate : q ≤ candidate := by
    rw [hCandidate]
    exact q_le_sumN_of_pos hyPos
  have hHorizon : candidate ≤ R := by omega
  have hbounded : total q (z candidate) ≤ candidate := by
    simpa using (bounded_frontier (a := 0) hCandidate
      (by simpa using hHorizon) hleader hyLeader hzLeader hzPos
      hTimeMono hLargeLoss)
  have hwindow : candidate + (candidate - q + 1) ≤ R := by omega
  exact clean_exists_after_bounded_frontier hwindow hbounded hzPos hDirtyLoss
theorem local_certificate_sound
    {q R candidate actual : Nat} {y : Nat → Nat}
    {z : Nat → Nat → Nat} {leader : Nat} {clean : Nat → Prop}
    (hCandidate : candidate = sumN q y)
    (hLength : 2 * candidate - q + 1 ≤ R)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : ∀ h, h ≤ R → z h leader = 1)
    (hzPos : ∀ h, h ≤ R → ∀ i, i < q → 0 < z h i)
    (hTimeMono : ∀ h k, h ≤ k → k ≤ R → ∀ i, i < q → z k i ≤ z h i)
    (hLargeLoss : LargeTargetLoss q R candidate y z)
    (hDirtyLoss : DirtyLoses q R z clean)
    (hCleanCounts : ∀ h, h < R → clean h → actual = candidate) :
    actual = candidate := by
  obtain ⟨t, ht, hc⟩ := clean_exists_in_certificate hCandidate hLength
    hyPos hleader hyLeader hzLeader hzPos hTimeMono hLargeLoss hDirtyLoss
  apply hCleanCounts (candidate + t)
  · have hqCandidate : q ≤ candidate := by
      rw [hCandidate]
      exact q_le_sumN_of_pos hyPos
    omega
  · exact hc
end DirectedCounting
end
section
namespace DirectedCounting
theorem hasOutgoingCut_of_support_stronglyConnected
    {q : ℕ} {M : ℕ → ℕ → ℕ}
    (hsc : StronglyConnected (fun i j : Fin q ↦ 0 < M i.1 j.1)) :
    HasOutgoingCut q M := by
  intro Q hQ hproper
  obtain ⟨i, hi, hQi⟩ := hQ
  obtain ⟨j, hj, hQj⟩ := hproper
  let S : Set (Fin q) := {k | Q k.1}
  have hSne : ∃ k, k ∈ S := ⟨⟨i, hi⟩, hQi⟩
  have hSproper : ∃ k, k ∉ S := ⟨⟨j, hj⟩, hQj⟩
  obtain ⟨u, v, hu, hv, huv⟩ := exists_edge_leaving hsc hSne hSproper
  exact ⟨u.1, v.1, u.2, v.2, hu, hv, huv⟩
theorem minimum_ratio_loss_of_support_stronglyConnected
    {q candidate : ℕ}
    {M : ℕ → ℕ → ℕ} {d y old target : ℕ → ℕ}
    {leader : ℕ}
    (hCandidate : candidate = sumN q y)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hLarge : candidate < total q target)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hsc : StronglyConnected (fun i j : Fin q ↦ 0 < M i.1 j.1))
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i) :
    ∃ i, IsMinRatio q target y i ∧ target i < old i := by
  exact minimum_ratio_loss hCandidate hyPos hleader hyLeader hzLeader
    hLarge hMono hBalance (hasOutgoingCut_of_support_stronglyConnected hsc)
    hDemand
theorem normalized_subsolution_eq_of_support_stronglyConnected
    {q : ℕ} {M : ℕ → ℕ → ℕ} {d y b : ℕ → ℕ}
    {leader : ℕ}
    (hyPos : ∀ i, i < q → 0 < y i)
    (hbPos : ∀ i, i < q → 0 < b i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hbLeader : b leader = 1)
    (hBalance : BalancedRowSystem q M d y)
    (hsc : StronglyConnected (fun i j : Fin q ↦ 0 < M i.1 j.1))
    (hSub : ∀ i, i < q → rowSum q M b i ≤ d i * b i) :
    ∀ i, i < q → b i = y i := by
  exact normalized_subsolution_eq_on hyPos hbPos hleader hyLeader hbLeader
    hBalance (hasOutgoingCut_of_support_stronglyConnected hsc) hSub
end DirectedCounting
end
section
namespace DirectedCounting
def DiffersOn (q : Nat) (x y : Nat → Nat) : Prop :=
  ∃ i, i < q ∧ x i ≠ y i
theorem minimum_ratio_loss_of_diff
    {q : Nat}
    {M : Nat → Nat → Nat} {d y old target : Nat → Nat}
    {leader : Nat}
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hDiff : DiffersOn q target y)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i) :
    ∃ i, IsMinRatio q target y i ∧ target i < old i := by
  have hq : 0 < q := by omega
  obtain ⟨base, hbase⟩ := exists_min_ratio (z := target) (y := y) hq hyPos
  let Q : Nat → Prop := fun k => target base * y k = target k * y base
  have hbaseQ : Q base := by simp [Q]
  have hproper : ∃ j, j < q ∧ ¬ Q j := by
    by_contra hex
    have hallQ : ∀ j, j < q → Q j := by
      intro j hj
      by_cases hQj : Q j
      · exact hQj
      · exact False.elim (hex ⟨j, hj, hQj⟩)
    have hbaseLeader := hallQ leader hleader
    have hbaseEq : target base = y base := by
      simpa [Q, hyLeader, hzLeader] using hbaseLeader
    have hyBase : 0 < y base := hyPos base hbase.1
    have htargetEq : ∀ j, j < q → target j = y j := by
      intro j hj
      have he := hallQ j hj
      simp only [Q, hbaseEq] at he
      have he' : y j * y base = target j * y base := by
        simpa [Nat.mul_comm] using he
      exact (Nat.mul_right_cancel hyBase he').symm
    obtain ⟨j, hj, hne⟩ := hDiff
    exact hne (htargetEq j hj)
  obtain ⟨i, j, hi, hj, hiQ, hjQ, hMij⟩ :=
    hCut Q ⟨base, hbase.1, hbaseQ⟩ hproper
  have hyBase : 0 < y base := hyPos base hbase.1
  have hminI : IsMinRatio q target y i :=
    minRatio_transfer hbase hi hiQ hyBase
  have hcrossNe : ¬ target i * y j = target j * y i := by
    intro hij
    apply hjQ
    exact ratioEq_trans hiQ hij (hyPos i hi)
  have hcrossStrict : target i * y j < target j * y i :=
    Nat.lt_of_le_of_ne (hminI.2 j hj) hcrossNe
  have htermMono : ∀ k, k < q →
      target i * (M i k * y k) ≤ y i * (M i k * target k) := by
    intro k hk
    have hs := Nat.mul_le_mul_left (M i k) (hminI.2 k hk)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs
  have htermStrict :
      target i * (M i j * y j) < y i * (M i j * target j) := by
    have hs := Nat.mul_lt_mul_of_pos_left hcrossStrict hMij
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs
  have hsumStrict := sumN_lt_of_mono_of_lt htermMono j hj htermStrict
  have hweighted :
      target i * rowSum q M y i < y i * rowSum q M target i := by
    simpa [rowSum, mul_sumN, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hsumStrict
  have hemitsScaled :
      y i * (d i * target i) < y i * rowSum q M target i := by
    rw [hBalance i hi] at hweighted
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hweighted
  have hemits : d i * target i < rowSum q M target i :=
    Nat.lt_of_mul_lt_mul_left hemitsScaled
  have hdrop : target i < old i := by
    have hle := hMono i hi
    by_cases heq : old i = target i
    · have hdemand := hDemand i hi heq
      omega
    · omega
  exact ⟨i, hminI, hdrop⟩
theorem minimum_ratio_loss_of_diff_of_support_stronglyConnected
    {q : Nat}
    {M : Nat → Nat → Nat} {d y old target : Nat → Nat}
    {leader : Nat}
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hDiff : DiffersOn q target y)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hsc : StronglyConnected (fun i j : Fin q ↦ 0 < M i.1 j.1))
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i) :
    ∃ i, IsMinRatio q target y i ∧ target i < old i := by
  exact minimum_ratio_loss_of_diff hyPos hleader hyLeader hzLeader hDiff
    hMono hBalance (hasOutgoingCut_of_support_stronglyConnected hsc) hDemand
def crossFiberCredit (reference matching : Nat) : Nat :=
  if reference < matching then 2 * reference - 1
  else reference + matching - 2
theorem crossFiberCredit_zero_loss_counterexample :
    0 < 1 ∧ crossFiberCredit 1 0 = crossFiberCredit 1 1 := by
  decide
def fixedFrontierCredit (q : Nat) (y z : Nat → Nat) : Nat :=
  sumN q (fun i ↦ crossFiberCredit (y i) (z i))
theorem crossFiberCredit_mono_matching
    {y old target : Nat} (hTarget : target ≤ old) :
    crossFiberCredit y target ≤ crossFiberCredit y old := by
  unfold crossFiberCredit
  split <;> split <;> omega
theorem crossFiberCredit_strict_of_loss
    {y old target : Nat}
    (hy : 0 < y) (hTargetPos : 0 < target)
    (hBelow : target ≤ y) (hLoss : target < old) :
    crossFiberCredit y target < crossFiberCredit y old := by
  unfold crossFiberCredit
  split <;> split <;> omega
theorem fixedFrontierCredit_strict_of_loss
    {q : Nat} {y old target : Nat → Nat} {i : Nat}
    (hyPos : ∀ j, j < q → 0 < y j)
    (hTargetPos : ∀ j, j < q → 0 < target j)
    (hMono : ∀ j, j < q → target j ≤ old j)
    (hi : i < q) (hBelow : target i ≤ y i)
    (hLoss : target i < old i) :
    fixedFrontierCredit q y target < fixedFrontierCredit q y old := by
  unfold fixedFrontierCredit
  apply sumN_lt_of_mono_of_lt
  · intro j hj
    exact crossFiberCredit_mono_matching (hMono j hj)
  · exact hi
  · exact crossFiberCredit_strict_of_loss (hyPos i hi)
      (hTargetPos i hi) hBelow hLoss
theorem fixedFrontierCredit_strict_of_diff
    {q : Nat}
    {M : Nat → Nat → Nat} {d y old target : Nat → Nat}
    {leader : Nat}
    (hyPos : ∀ i, i < q → 0 < y i)
    (hTargetPos : ∀ i, i < q → 0 < target i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hDiff : DiffersOn q target y)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i) :
    fixedFrontierCredit q y target < fixedFrontierCredit q y old := by
  obtain ⟨i, hmin, hLoss⟩ := minimum_ratio_loss_of_diff hyPos hleader
    hyLeader hzLeader hDiff hMono hBalance hCut hDemand
  exact fixedFrontierCredit_strict_of_loss hyPos hTargetPos hMono hmin.1
    (minRatio_le_candidate hmin hleader hyLeader hzLeader) hLoss
theorem fixedFrontierCredit_strict_of_equal_target_loss
    {q : Nat} {y old target : Nat → Nat} {i : Nat}
    (hyPos : ∀ j, j < q → 0 < y j)
    (hTargetPos : ∀ j, j < q → 0 < target j)
    (hMono : ∀ j, j < q → target j ≤ old j)
    (hTarget : ∀ j, j < q → target j = y j)
    (hi : i < q) (hLoss : target i < old i) :
    fixedFrontierCredit q y target < fixedFrontierCredit q y old := by
  exact fixedFrontierCredit_strict_of_loss hyPos hTargetPos hMono hi
    (by rw [hTarget i hi]) hLoss
end DirectedCounting
end
section
namespace DirectedCounting
open scoped BigOperators
def matchingMass {ι : Type*} [Fintype ι] (z : ι → ℕ) : ℕ :=
  ∑ i, z i
def crossDeficit {ι : Type*} [Fintype ι] (y z : ι → ℕ) : ℕ :=
  ∑ i, (y i - z i)
def surplusSet {ι : Type*} [Fintype ι] (y z : ι → ℕ) : Finset ι :=
  Finset.univ.filter fun i ↦ y i < z i
def surplusCount {ι : Type*} [Fintype ι] (y z : ι → ℕ) : ℕ :=
  (surplusSet y z).card
def crossExecutionCredit {ι : Type*} [Fintype ι]
    (order : ℕ) (y z : ι → ℕ) : ℕ :=
  surplusCount y z + (order - Fintype.card ι) +
    ((order - Fintype.card ι) - crossDeficit y z)
theorem card_le_sum_of_pos {ι : Type*} [Fintype ι]
    (f : ι → ℕ) (hf : ∀ i, 0 < f i) :
    Fintype.card ι ≤ ∑ i, f i := by
  calc
    Fintype.card ι = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i, f i :=
      Finset.sum_le_sum fun i _ ↦ Nat.succ_le_iff.mpr (hf i)
theorem crossDeficit_le_sum_sub_card_of_pos
    {ι : Type*} [Fintype ι] (y z : ι → ℕ)
    (hyPos : ∀ i, 0 < y i) (hzPos : ∀ i, 0 < z i) :
    crossDeficit y z ≤ (∑ i, y i) - Fintype.card ι := by
  have hpoint : ∀ i : ι, y i - z i ≤ y i - 1 := by
    intro i
    have := hzPos i
    omega
  rw [crossDeficit]
  calc
    (∑ i, (y i - z i)) ≤ ∑ i, (y i - 1) :=
      Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = (∑ i, y i) - ∑ _i : ι, 1 := by
      apply Finset.sum_tsub_distrib
      intro i _
      exact hyPos i
    _ = (∑ i, y i) - Fintype.card ι := by simp
def refinementFiber {Old New : Type*} [Fintype New] [DecidableEq Old]
    (parent : New → Old) (i : Old) : Finset New :=
  Finset.univ.filter fun j ↦ parent j = i
def fiberMass {Old New : Type*} [Fintype New] [DecidableEq Old]
    (parent : New → Old) (f : New → ℕ) (i : Old) : ℕ :=
  ∑ j ∈ refinementFiber parent i, f j
structure RefinementData (Old New : Type*) [Fintype Old] [Fintype New]
    [DecidableEq Old] where
  parent : New → Old
  yOld : Old → ℕ
  zOld : Old → ℕ
  yNew : New → ℕ
  zNew : New → ℕ
  yOld_pos : ∀ i, 0 < yOld i
  zOld_pos : ∀ i, 0 < zOld i
  yNew_pos : ∀ j, 0 < yNew j
  zNew_pos : ∀ j, 0 < zNew j
  y_conserve : ∀ i, fiberMass parent yNew i = yOld i
  z_subconserve : ∀ i, fiberMass parent zNew i ≤ zOld i
namespace RefinementData
variable {Old New : Type*} [Fintype Old] [Fintype New]
  [DecidableEq Old]
@[simp] theorem mem_refinementFiber (R : RefinementData Old New) (i : Old)
    (j : New) :
    j ∈ refinementFiber R.parent i ↔ R.parent j = i := by
  simp [refinementFiber]
theorem sum_fiberMass (R : RefinementData Old New) (f : New → ℕ) :
    (∑ i, fiberMass R.parent f i) = ∑ j, f j := by
  classical
  simpa [fiberMass, refinementFiber] using
    (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset New))
      (t := (Finset.univ : Finset Old))
      (g := R.parent)
      (fun _ _ ↦ Finset.mem_univ _) f)
theorem referenceMass_eq (R : RefinementData Old New) :
    (∑ j, R.yNew j) = ∑ i, R.yOld i := by
  rw [← R.sum_fiberMass R.yNew]
  exact Finset.sum_congr rfl fun i _ ↦ R.y_conserve i
theorem matchingMass_mono (R : RefinementData Old New) :
    matchingMass R.zNew ≤ matchingMass R.zOld := by
  rw [matchingMass, matchingMass, ← R.sum_fiberMass R.zNew]
  exact Finset.sum_le_sum fun i _ ↦ R.z_subconserve i
theorem crossDeficit_nonneg (R : RefinementData Old New) :
    0 ≤ crossDeficit R.yOld R.zOld := Nat.zero_le _
theorem parent_deficit_le_children (R : RefinementData Old New) (i : Old) :
    R.yOld i - R.zOld i ≤
      ∑ j ∈ refinementFiber R.parent i, (R.yNew j - R.zNew j) := by
  let F := refinementFiber R.parent i
  have hpoint : ∀ j ∈ F, R.yNew j ≤ R.zNew j + (R.yNew j - R.zNew j) := by
    intro j _
    omega
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  have hy := R.y_conserve i
  have hz := R.z_subconserve i
  change (∑ j ∈ F, R.yNew j) = R.yOld i at hy
  change (∑ j ∈ F, R.zNew j) ≤ R.zOld i at hz
  apply Nat.sub_le_iff_le_add.mpr
  calc
    R.yOld i = ∑ j ∈ F, R.yNew j := hy.symm
    _ ≤ (∑ j ∈ F, R.zNew j) +
        (∑ j ∈ F, (R.yNew j - R.zNew j)) := hsum
    _ ≤ R.zOld i + (∑ j ∈ F, (R.yNew j - R.zNew j)) :=
      Nat.add_le_add_right hz _
    _ = (∑ j ∈ F, (R.yNew j - R.zNew j)) + R.zOld i := by omega
theorem crossDeficit_mono (R : RefinementData Old New) :
    crossDeficit R.yOld R.zOld ≤ crossDeficit R.yNew R.zNew := by
  rw [crossDeficit, crossDeficit, ← R.sum_fiberMass
    (fun j ↦ R.yNew j - R.zNew j)]
  exact Finset.sum_le_sum fun i _ ↦ R.parent_deficit_le_children i
theorem crossDeficit_le_reference_sub_card (R : RefinementData Old New)
    (hyPos : ∀ i, 0 < R.yOld i)
    (hzPos : ∀ i, 0 < R.zOld i) :
    crossDeficit R.yOld R.zOld ≤ (∑ i, R.yOld i) - Fintype.card Old := by
  exact crossDeficit_le_sum_sub_card_of_pos R.yOld R.zOld hyPos hzPos
omit [DecidableEq Old] in
theorem surplusCount_le_card (y z : Old → ℕ) :
    surplusCount y z ≤ Fintype.card Old := by
  unfold surplusCount
  calc
    (surplusSet y z).card ≤ (Finset.univ : Finset Old).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = Fintype.card Old := Finset.card_univ
theorem exists_nonsurplus_child (R : RefinementData Old New) (i : Old)
    (hi : ¬ R.yOld i < R.zOld i) :
    ∃ j : New, R.parent j = i ∧ ¬ R.yNew j < R.zNew j := by
  classical
  let F := refinementFiber R.parent i
  have hy := R.y_conserve i
  have hz := R.z_subconserve i
  change (∑ j ∈ F, R.yNew j) = R.yOld i at hy
  change (∑ j ∈ F, R.zNew j) ≤ R.zOld i at hz
  have hF : F.Nonempty := by
    by_contra hempty
    have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [hzero] at hy
    simp only [Finset.sum_empty] at hy
    have hp := R.yOld_pos i
    omega
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ j ∈ F, R.yNew j < R.zNew j := by
    intro j hj
    exact hnone j (R.mem_refinementFiber i j |>.mp hj)
  obtain ⟨j, hj⟩ := hF
  have hsumlt :
      (∑ k ∈ F, R.yNew k) < ∑ k ∈ F, R.zNew k :=
    Finset.sum_lt_sum
      (fun k hk ↦ Nat.le_of_lt (hstrict k hk))
      ⟨j, hj, hstrict j hj⟩
  omega
theorem nonsurplus_card_mono (R : RefinementData Old New) :
    Fintype.card {i : Old // ¬ R.yOld i < R.zOld i} ≤
      Fintype.card {j : New // ¬ R.yNew j < R.zNew j} := by
  classical
  let child : {i : Old // ¬ R.yOld i < R.zOld i} → New :=
    fun i ↦ Classical.choose (R.exists_nonsurplus_child i i.property)
  have hchild_parent : ∀ i, R.parent (child i) = i.1 := by
    intro i
    exact (Classical.choose_spec
      (R.exists_nonsurplus_child i i.property)).1
  have hchild_nonsurplus : ∀ i, ¬ R.yNew (child i) < R.zNew (child i) := by
    intro i
    exact (Classical.choose_spec
      (R.exists_nonsurplus_child i i.property)).2
  let lift : {i : Old // ¬ R.yOld i < R.zOld i} →
      {j : New // ¬ R.yNew j < R.zNew j} :=
    fun i ↦ ⟨child i, hchild_nonsurplus i⟩
  apply Fintype.card_le_of_injective lift
  intro i k hik
  apply Subtype.ext
  have hvals : child i = child k := congrArg Subtype.val hik
  have hp := congrArg R.parent hvals
  simpa [hchild_parent] using hp
theorem surplus_refinement_inequality (R : RefinementData Old New) :
    surplusCount R.yNew R.zNew + Fintype.card Old ≤
      surplusCount R.yOld R.zOld + Fintype.card New := by
  classical
  have hns := R.nonsurplus_card_mono
  have holdPart :
      Fintype.card {i : Old // ¬ R.yOld i < R.zOld i} +
          surplusCount R.yOld R.zOld = Fintype.card Old := by
    have hc := Fintype.card_subtype_compl
      (p := fun i : Old ↦ R.yOld i < R.zOld i)
    have hs :
        Fintype.card {i : Old // R.yOld i < R.zOld i} =
          surplusCount R.yOld R.zOld := by
      simp [surplusCount, surplusSet, Fintype.card_subtype]
    have hle := surplusCount_le_card R.yOld R.zOld
    rw [hs] at hc
    omega
  have hnewPart :
      Fintype.card {j : New // ¬ R.yNew j < R.zNew j} +
          surplusCount R.yNew R.zNew = Fintype.card New := by
    have hc := Fintype.card_subtype_compl
      (p := fun j : New ↦ R.yNew j < R.zNew j)
    have hs :
        Fintype.card {j : New // R.yNew j < R.zNew j} =
          surplusCount R.yNew R.zNew := by
      simp [surplusCount, surplusSet, Fintype.card_subtype]
    have hle := surplusCount_le_card R.yNew R.zNew
    rw [hs] at hc
    omega
  omega
theorem classCount_mono (R : RefinementData Old New) :
    Fintype.card Old ≤ Fintype.card New := by
  classical
  have hex : ∀ i : Old, ∃ j : New, R.parent j = i := by
    intro i
    let F := refinementFiber R.parent i
    have hy := R.y_conserve i
    have hF : F.Nonempty := by
      by_contra hempty
      have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      change (∑ j ∈ F, R.yNew j) = R.yOld i at hy
      rw [hzero] at hy
      simp only [Finset.sum_empty] at hy
      have hp := R.yOld_pos i
      omega
    obtain ⟨j, hj⟩ := hF
    exact ⟨j, (R.mem_refinementFiber i j).mp hj⟩
  choose representative hparent using hex
  apply Fintype.card_le_of_injective representative
  intro i k hik
  have hp := congrArg R.parent hik
  simpa [hparent] using hp
def classRefinementCredit (_R : RefinementData Old New) : ℕ :=
  Fintype.card New - Fintype.card Old
def deficitRefinementCredit (R : RefinementData Old New) : ℕ :=
  crossDeficit R.yNew R.zNew - crossDeficit R.yOld R.zOld
theorem classCount_update (R : RefinementData Old New) :
    Fintype.card New = Fintype.card Old + R.classRefinementCredit := by
  have hq := R.classCount_mono
  unfold classRefinementCredit
  omega
theorem crossDeficit_update (R : RefinementData Old New) :
    crossDeficit R.yNew R.zNew =
      crossDeficit R.yOld R.zOld + R.deficitRefinementCredit := by
  have hΔ := R.crossDeficit_mono
  unfold deficitRefinementCredit
  omega
theorem surplus_growth_by_refinementCredits (R : RefinementData Old New) :
    surplusCount R.yNew R.zNew ≤
      surplusCount R.yOld R.zOld + R.classRefinementCredit +
        R.deficitRefinementCredit := by
  have hP := R.surplus_refinement_inequality
  have hq := R.classCount_mono
  unfold classRefinementCredit deficitRefinementCredit
  omega
theorem refinement_state_bounds (R : RefinementData Old New) (order : ℕ)
    (hOrder : (∑ i, R.yOld i) = order) :
    Fintype.card Old ≤ order ∧
      crossDeficit R.yOld R.zOld ≤ order - Fintype.card Old ∧
      Fintype.card New ≤ order ∧
      crossDeficit R.yNew R.zNew ≤ order - Fintype.card New := by
  have hNewOrder : (∑ j, R.yNew j) = order := by
    rw [R.referenceMass_eq, hOrder]
  have hqOld := card_le_sum_of_pos R.yOld R.yOld_pos
  have hqNew := card_le_sum_of_pos R.yNew R.yNew_pos
  have hΔOld := crossDeficit_le_sum_sub_card_of_pos
    R.yOld R.zOld R.yOld_pos R.zOld_pos
  have hΔNew := crossDeficit_le_sum_sub_card_of_pos
    R.yNew R.zNew R.yNew_pos R.zNew_pos
  simpa [hOrder, hNewOrder] using And.intro hqOld
    (And.intro hΔOld (And.intro hqNew hΔNew))
theorem crossExecutionCredit_mono (R : RefinementData Old New) (order : ℕ)
    (hOrder : (∑ i, R.yOld i) = order) :
    crossExecutionCredit order R.yNew R.zNew ≤
      crossExecutionCredit order R.yOld R.zOld := by
  obtain ⟨hqOld, hΔOld, hqNew, hΔNew⟩ :=
    R.refinement_state_bounds order hOrder
  have hq := R.classCount_mono
  have hΔ := R.crossDeficit_mono
  have hP := R.surplus_refinement_inequality
  unfold crossExecutionCredit
  omega
theorem crossExecutionCredit_strict_of_classRefinement
    (R : RefinementData Old New) (order : ℕ)
    (hOrder : (∑ i, R.yOld i) = order)
    (hBranch : Fintype.card Old < Fintype.card New) :
    crossExecutionCredit order R.yNew R.zNew <
      crossExecutionCredit order R.yOld R.zOld := by
  obtain ⟨hqOld, hΔOld, hqNew, hΔNew⟩ :=
    R.refinement_state_bounds order hOrder
  have hΔ := R.crossDeficit_mono
  have hP := R.surplus_refinement_inequality
  unfold crossExecutionCredit
  omega
theorem crossExecutionCredit_strict_of_deficitIncrease
    (R : RefinementData Old New) (order : ℕ)
    (hOrder : (∑ i, R.yOld i) = order)
    (hDeficit : crossDeficit R.yOld R.zOld <
      crossDeficit R.yNew R.zNew) :
    crossExecutionCredit order R.yNew R.zNew <
      crossExecutionCredit order R.yOld R.zOld := by
  obtain ⟨hqOld, hΔOld, hqNew, hΔNew⟩ :=
    R.refinement_state_bounds order hOrder
  have hq := R.classCount_mono
  have hP := R.surplus_refinement_inequality
  unfold crossExecutionCredit
  omega
theorem crossExecutionCredit_strict_of_surplusDecrease
    (R : RefinementData Old New) (order : ℕ)
    (hOrder : (∑ i, R.yOld i) = order)
    (hSurplus : surplusCount R.yNew R.zNew <
      surplusCount R.yOld R.zOld) :
    crossExecutionCredit order R.yNew R.zNew <
      crossExecutionCredit order R.yOld R.zOld := by
  obtain ⟨hqOld, hΔOld, hqNew, hΔNew⟩ :=
    R.refinement_state_bounds order hOrder
  have hq := R.classCount_mono
  have hΔ := R.crossDeficit_mono
  unfold crossExecutionCredit
  omega
theorem crossExecutionCredit_strict_of_payment
    (R : RefinementData Old New) (order : ℕ)
    (hOrder : (∑ i, R.yOld i) = order)
    (hPayment :
      Fintype.card Old < Fintype.card New ∨
      crossDeficit R.yOld R.zOld < crossDeficit R.yNew R.zNew ∨
      surplusCount R.yNew R.zNew < surplusCount R.yOld R.zOld) :
    crossExecutionCredit order R.yNew R.zNew <
      crossExecutionCredit order R.yOld R.zOld := by
  rcases hPayment with hClass | hDeficit | hSurplus
  · exact R.crossExecutionCredit_strict_of_classRefinement
      order hOrder hClass
  · exact R.crossExecutionCredit_strict_of_deficitIncrease
      order hOrder hDeficit
  · exact R.crossExecutionCredit_strict_of_surplusDecrease
      order hOrder hSurplus
theorem crossExecutionCredit_add_one_le_of_classRefinement
    (R : RefinementData Old New) (order : ℕ)
    (hOrder : (∑ i, R.yOld i) = order)
    (hBranch : Fintype.card Old < Fintype.card New) :
    crossExecutionCredit order R.yNew R.zNew + 1 ≤
      crossExecutionCredit order R.yOld R.zOld := by
  exact R.crossExecutionCredit_strict_of_classRefinement order hOrder hBranch
def StrictDeficitPayment (R : RefinementData Old New) : Prop :=
  crossDeficit R.yOld R.zOld < crossDeficit R.yNew R.zNew
def StrictMassPayment (R : RefinementData Old New) : Prop :=
  matchingMass R.zNew < matchingMass R.zOld
def StrictClassRefinement (_R : RefinementData Old New) : Prop :=
  Fintype.card Old < Fintype.card New
theorem deficit_add_one_le_of_payment (R : RefinementData Old New)
    (h : R.StrictDeficitPayment) :
    crossDeficit R.yOld R.zOld + 1 ≤ crossDeficit R.yNew R.zNew := by
  exact h
theorem mass_add_one_le_of_payment (R : RefinementData Old New)
    (h : R.StrictMassPayment) :
    matchingMass R.zNew + 1 ≤ matchingMass R.zOld := by
  exact h
theorem class_add_one_le_of_refinement (R : RefinementData Old New)
    (h : R.StrictClassRefinement) :
    Fintype.card Old + 1 ≤ Fintype.card New := by
  exact h
end RefinementData
end DirectedCounting
end
section
namespace DirectedCounting
theorem fixedPotential_strict_of_diff
    {q : Nat}
    {M : Nat → Nat → Nat} {d y old target : Nat → Nat}
    {leader : Nat}
    (hyPos : ∀ i, i < q → 0 < y i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hDiff : DiffersOn q target y)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i) :
    potential q y old < potential q y target := by
  obtain ⟨i, hMin, hLoss⟩ := minimum_ratio_loss_of_diff
    hyPos hleader hyLeader hzLeader hDiff hMono hBalance hCut hDemand
  exact potential_strict_of_min_loss hMono hMin.1
    (minRatio_le_candidate hMin hleader hyLeader hzLeader) hLoss
def branchingPrefixPotential
    (candidate classCount deficit surplus : Nat) : Nat :=
  surplus + (candidate - classCount) +
    ((candidate - classCount) - deficit)
def indexedDeficit (q : Nat) (y z : Nat → Nat) : Nat :=
  sumN q (fun i ↦ y i - z i)
def indexedSurplus (q : Nat) (y z : Nat → Nat) : Nat :=
  sumN q (fun i ↦ if y i < z i then 1 else 0)
theorem sumN_eq_fin_sum (q : Nat) (f : Nat → Nat) :
    sumN q f = ∑ i : Fin q, f i.1 := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction q with
  | zero => simp
  | succ q ih =>
      simp only [sumN_succ, Finset.sum_range_succ, ih]
theorem indexedDeficit_eq_crossDeficit_fin
    (q : Nat) (y z : Nat → Nat) :
    indexedDeficit q y z =
      crossDeficit (fun i : Fin q ↦ y i.1) (fun i : Fin q ↦ z i.1) := by
  unfold indexedDeficit crossDeficit
  exact sumN_eq_fin_sum q (fun i ↦ y i - z i)
theorem indexedSurplus_eq_surplusCount_fin
    (q : Nat) (y z : Nat → Nat) :
    indexedSurplus q y z =
      surplusCount (fun i : Fin q ↦ y i.1) (fun i : Fin q ↦ z i.1) := by
  unfold indexedSurplus surplusCount surplusSet
  rw [sumN_eq_fin_sum]
  simp
theorem branchingPrefixPotential_eq_crossExecutionCredit_fin
    (candidate q : Nat) (y z : Nat → Nat) :
    branchingPrefixPotential candidate q
        (indexedDeficit q y z) (indexedSurplus q y z) =
      crossExecutionCredit candidate
        (fun i : Fin q ↦ y i.1) (fun i : Fin q ↦ z i.1) := by
  rw [indexedDeficit_eq_crossDeficit_fin,
    indexedSurplus_eq_surplusCount_fin]
  simp [branchingPrefixPotential, crossExecutionCredit]
theorem sumN_add_distrib (q : Nat) (f g : Nat → Nat) :
    sumN q (fun i ↦ f i + g i) = sumN q f + sumN q g := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [sumN_succ, ih]
      omega
theorem sumN_sub_distrib_of_le
    {q : Nat} {f g : Nat → Nat}
    (hLe : ∀ i, i < q → g i ≤ f i) :
    sumN q (fun i ↦ f i - g i) = sumN q f - sumN q g := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [sumN_succ]
      rw [ih (fun i hi ↦ hLe i (by omega))]
      have hPrefix : sumN q g ≤ sumN q f :=
        sumN_mono (fun i hi ↦ hLe i (by omega))
      have hLast := hLe q (by omega)
      omega
theorem sumN_one (q : Nat) : sumN q (fun _ ↦ 1) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [sumN_succ, ih]
theorem crossFiberCredit_eq_resources
    {reference matching : Nat}
    (hReference : 0 < reference) (hMatching : 0 < matching) :
    crossFiberCredit reference matching =
      (if reference < matching then 1 else 0) +
        ((reference - 1) +
          ((reference - 1) - (reference - matching))) := by
  unfold crossFiberCredit
  by_cases hSurplus : reference < matching
  · simp [hSurplus]
    omega
  · simp [hSurplus]
    omega
theorem fixedFrontierCredit_eq_branchingPrefixPotential
    {q candidate : Nat} {y z : Nat → Nat}
    (hCandidate : candidate = sumN q y)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hzPos : ∀ i, i < q → 0 < z i) :
    fixedFrontierCredit q y z =
      branchingPrefixPotential candidate q
        (indexedDeficit q y z) (indexedSurplus q y z) := by
  let remaining : Nat → Nat := fun i ↦ y i - 1
  let deficit : Nat → Nat := fun i ↦ y i - z i
  have hDeficitLe : ∀ i, i < q → deficit i ≤ remaining i := by
    intro i hi
    have hy := hyPos i hi
    have hz := hzPos i hi
    simp only [deficit, remaining]
    omega
  have hRemaining : sumN q remaining = sumN q y - q := by
    have hsub := sumN_sub_distrib_of_le
      (q := q) (f := y) (g := fun _ ↦ 1)
      (fun i hi ↦ (hyPos i hi))
    rw [sumN_one] at hsub
    exact hsub
  have hAfterDeficit :
      sumN q (fun i ↦ remaining i - deficit i) =
        sumN q remaining - sumN q deficit :=
    sumN_sub_distrib_of_le hDeficitLe
  calc
    fixedFrontierCredit q y z =
        sumN q (fun i ↦
          (if y i < z i then 1 else 0) +
            (remaining i + (remaining i - deficit i))) := by
      unfold fixedFrontierCredit
      apply sumN_congr
      intro i hi
      exact crossFiberCredit_eq_resources (hyPos i hi) (hzPos i hi)
    _ = indexedSurplus q y z +
        (sumN q remaining +
          sumN q (fun i ↦ remaining i - deficit i)) := by
      rw [sumN_add_distrib]
      rw [sumN_add_distrib]
      rfl
    _ = branchingPrefixPotential candidate q
        (indexedDeficit q y z) (indexedSurplus q y z) := by
      unfold branchingPrefixPotential indexedDeficit indexedSurplus
      simp only [deficit] at hAfterDeficit
      rw [hRemaining, hAfterDeficit, hCandidate]
      omega
theorem branchingPrefixPotential_strict_of_diff
    {q candidate : Nat}
    {M : Nat → Nat → Nat} {d y old target : Nat → Nat}
    {leader : Nat}
    (hCandidate : candidate = sumN q y)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hTargetPos : ∀ i, i < q → 0 < target i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hDiff : DiffersOn q target y)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i) :
    branchingPrefixPotential candidate q
        (indexedDeficit q y target) (indexedSurplus q y target) <
      branchingPrefixPotential candidate q
        (indexedDeficit q y old) (indexedSurplus q y old) := by
  have hOldPos : ∀ i, i < q → 0 < old i := by
    intro i hi
    exact Nat.lt_of_lt_of_le (hTargetPos i hi) (hMono i hi)
  rw [← fixedFrontierCredit_eq_branchingPrefixPotential
      hCandidate hyPos hTargetPos,
    ← fixedFrontierCredit_eq_branchingPrefixPotential
      hCandidate hyPos hOldPos]
  exact fixedFrontierCredit_strict_of_diff hyPos hTargetPos hleader
    hyLeader hzLeader hDiff hMono hBalance hCut hDemand
theorem branchingPrefixPotential_strict_of_false_nonbranching
    {q candidate actual : Nat}
    {M : Nat → Nat → Nat} {d y old target : Nat → Nat}
    {leader : Nat}
    (hCandidate : candidate = sumN q y)
    (hyPos : ∀ i, i < q → 0 < y i)
    (hTargetPos : ∀ i, i < q → 0 < target i)
    (hleader : leader < q)
    (hyLeader : y leader = 1)
    (hzLeader : target leader = 1)
    (hMono : ∀ i, i < q → target i ≤ old i)
    (hBalance : BalancedRowSystem q M d y)
    (hCut : HasOutgoingCut q M)
    (hDemand : ∀ i, i < q → old i = target i →
      rowSum q M target i ≤ d i * target i)
    (hFalse : actual ≠ candidate)
    (hCleanClosure :
      (∀ i, i < q → target i = y i) →
      (∀ i, i < q → old i = target i) →
      actual = candidate) :
    branchingPrefixPotential candidate q
        (indexedDeficit q y target) (indexedSurplus q y target) <
      branchingPrefixPotential candidate q
        (indexedDeficit q y old) (indexedSurplus q y old) := by
  by_cases hDiff : DiffersOn q target y
  · exact branchingPrefixPotential_strict_of_diff hCandidate hyPos
      hTargetPos hleader hyLeader hzLeader hDiff hMono hBalance hCut hDemand
  · have hTarget : ∀ i, i < q → target i = y i := by
      intro i hi
      by_contra hNe
      exact hDiff ⟨i, hi, hNe⟩
    have hLoss : ∃ i, i < q ∧ target i < old i := by
      by_contra hNoLoss
      have hClean : ∀ i, i < q → old i = target i := by
        intro i hi
        have hLe := hMono i hi
        have hNotLt : ¬ target i < old i := by
          intro hLt
          exact hNoLoss ⟨i, hi, hLt⟩
        omega
      exact hFalse (hCleanClosure hTarget hClean)
    obtain ⟨i, hi, hLossAt⟩ := hLoss
    have hOldPos : ∀ j, j < q → 0 < old j := by
      intro j hj
      exact Nat.lt_of_lt_of_le (hTargetPos j hj) (hMono j hj)
    rw [← fixedFrontierCredit_eq_branchingPrefixPotential
        hCandidate hyPos hTargetPos,
      ← fixedFrontierCredit_eq_branchingPrefixPotential
        hCandidate hyPos hOldPos]
    exact fixedFrontierCredit_strict_of_equal_target_loss hyPos hTargetPos
      hMono hTarget hi hLossAt
structure BranchingPrefixState (candidate : Nat) where
  classCount : Nat
  deficit : Nat
  surplus : Nat
  classCount_le : classCount ≤ candidate
  deficit_le : deficit ≤ candidate - classCount
namespace BranchingPrefixState
def value {candidate : Nat} (state : BranchingPrefixState candidate) : Nat :=
  branchingPrefixPotential candidate state.classCount state.deficit
    state.surplus
structure RefinementCredits {candidate : Nat}
    (old new : BranchingPrefixState candidate) where
  classCredit : Nat
  deficitCredit : Nat
  class_update : new.classCount = old.classCount + classCredit
  deficit_update : new.deficit = old.deficit + deficitCredit
  surplus_growth : new.surplus ≤
    old.surplus + classCredit + deficitCredit
namespace RefinementCredits
theorem value_strict_of_classCredit
    {candidate : Nat} {old new : BranchingPrefixState candidate}
    (credits : RefinementCredits old new)
    (hCredit : 0 < credits.classCredit) :
    new.value < old.value := by
  unfold BranchingPrefixState.value branchingPrefixPotential
  have holdClass := old.classCount_le
  have hnewClass := new.classCount_le
  have holdDeficit := old.deficit_le
  have hnewDeficit := new.deficit_le
  have hclass := credits.class_update
  have hdeficit := credits.deficit_update
  have hsurplus := credits.surplus_growth
  omega
theorem value_strict_of_nonbranching_payment
    {candidate : Nat} {old new : BranchingPrefixState candidate}
    (credits : RefinementCredits old new)
    (hNoClassCredit : credits.classCredit = 0)
    (hSurplusMono : new.surplus ≤ old.surplus)
    (hPayment : 0 < credits.deficitCredit ∨
      new.surplus < old.surplus) :
    new.value < old.value := by
  unfold BranchingPrefixState.value branchingPrefixPotential
  have holdClass := old.classCount_le
  have hnewClass := new.classCount_le
  have holdDeficit := old.deficit_le
  have hnewDeficit := new.deficit_le
  have hclass := credits.class_update
  have hdeficit := credits.deficit_update
  rcases hPayment with hDeficit | hSurplus
  · omega
  · omega
end RefinementCredits
theorem initial_value_le
    {candidate actual : Nat} (state : BranchingPrefixState candidate)
    (hCandidate : 2 ≤ candidate)
    (hClasses : state.classCount = 2)
    (hDeficit : state.deficit = candidate - actual)
    (hSurplus : state.surplus = if candidate < actual then 1 else 0) :
    state.value ≤ 2 * candidate - 3 := by
  unfold BranchingPrefixState.value branchingPrefixPotential
  by_cases hLarger : candidate < actual
  · rw [hClasses, hDeficit, hSurplus, if_pos hLarger]
    omega
  · rw [hClasses, hDeficit, hSurplus, if_neg hLarger]
    omega
variable {Old New : Type*} [Fintype Old] [Fintype New]
  [DecidableEq Old]
noncomputable def oldStateOfRefinement
    (R : RefinementData Old New) (order : Nat)
    (hOrder : (∑ i, R.yOld i) = order) : BranchingPrefixState order :=
  { classCount := Fintype.card Old
    deficit := crossDeficit R.yOld R.zOld
    surplus := surplusCount R.yOld R.zOld
    classCount_le := (R.refinement_state_bounds order hOrder).1
    deficit_le := (R.refinement_state_bounds order hOrder).2.1 }
noncomputable def newStateOfRefinement
    (R : RefinementData Old New) (order : Nat)
    (hOrder : (∑ i, R.yOld i) = order) : BranchingPrefixState order :=
  { classCount := Fintype.card New
    deficit := crossDeficit R.yNew R.zNew
    surplus := surplusCount R.yNew R.zNew
    classCount_le := (R.refinement_state_bounds order hOrder).2.2.1
    deficit_le := (R.refinement_state_bounds order hOrder).2.2.2 }
noncomputable def creditsOfRefinement
    (R : RefinementData Old New) (order : Nat)
    (hOrder : (∑ i, R.yOld i) = order) :
    RefinementCredits (oldStateOfRefinement R order hOrder)
      (newStateOfRefinement R order hOrder) where
  classCredit := R.classRefinementCredit
  deficitCredit := R.deficitRefinementCredit
  class_update := by
    simpa [oldStateOfRefinement, newStateOfRefinement] using
      R.classCount_update
  deficit_update := by
    simpa [oldStateOfRefinement, newStateOfRefinement] using
      R.crossDeficit_update
  surplus_growth := by
    simpa [oldStateOfRefinement, newStateOfRefinement] using
      R.surplus_growth_by_refinementCredits
theorem oldState_value_eq_crossExecutionCredit
    (R : RefinementData Old New) (order : Nat)
    (hOrder : (∑ i, R.yOld i) = order) :
    (oldStateOfRefinement R order hOrder).value =
      crossExecutionCredit order R.yOld R.zOld := by
  simp [BranchingPrefixState.value, branchingPrefixPotential,
    crossExecutionCredit, oldStateOfRefinement]
theorem newState_value_eq_crossExecutionCredit
    (R : RefinementData Old New) (order : Nat)
    (hOrder : (∑ i, R.yOld i) = order) :
    (newStateOfRefinement R order hOrder).value =
      crossExecutionCredit order R.yNew R.zNew := by
  simp [BranchingPrefixState.value, branchingPrefixPotential,
    crossExecutionCredit, newStateOfRefinement]
theorem creditsOfRefinement_classCredit_pos
    (R : RefinementData Old New) (order : Nat)
    (hOrder : (∑ i, R.yOld i) = order)
    (hBranch : Fintype.card Old < Fintype.card New) :
    0 < (creditsOfRefinement R order hOrder).classCredit := by
  simp only [creditsOfRefinement]
  unfold RefinementData.classRefinementCredit
  omega
theorem value_strict_of_refinementData_branch
    (R : RefinementData Old New) (order : Nat)
    (hOrder : (∑ i, R.yOld i) = order)
    (hBranch : Fintype.card Old < Fintype.card New) :
    (newStateOfRefinement R order hOrder).value <
      (oldStateOfRefinement R order hOrder).value := by
  rw [oldState_value_eq_crossExecutionCredit,
    newState_value_eq_crossExecutionCredit]
  exact R.crossExecutionCredit_strict_of_classRefinement
    order hOrder hBranch
end BranchingPrefixState
theorem branchingPrefixPotential_initial_larger
    {candidate : Nat} (hCandidate : 2 ≤ candidate) :
    branchingPrefixPotential candidate 2 0 1 = 2 * candidate - 3 := by
  unfold branchingPrefixPotential
  omega
theorem branchingPrefixPotential_initial_smaller_le
    {candidate actual : Nat}
    (hActual : 2 ≤ actual) (hSmaller : actual < candidate) :
    branchingPrefixPotential candidate 2 (candidate - actual) 0 ≤
      2 * candidate - 3 := by
  unfold branchingPrefixPotential
  omega
def initialTwoClassProfile (order i : Nat) : Nat :=
  if i = 0 then 1 else order - 1
theorem initialTwoClassProfile_total {order : Nat} (hOrder : 1 ≤ order) :
    sumN 2 (initialTwoClassProfile order) = order := by
  simp [sumN, initialTwoClassProfile]
  omega
theorem initialTwoClassProfile_pos {order : Nat} (hOrder : 2 ≤ order) :
    ∀ i, i < 2 → 0 < initialTwoClassProfile order i := by
  intro i hi
  have hiCases : i = 0 ∨ i = 1 := by omega
  rcases hiCases with rfl | rfl
  · simp [initialTwoClassProfile]
  · simp [initialTwoClassProfile]
    omega
theorem initialTwoClassProfile_deficit
    {candidate actual : Nat} (_hCandidate : 2 ≤ candidate)
    (hActual : 2 ≤ actual) :
    indexedDeficit 2 (initialTwoClassProfile candidate)
      (initialTwoClassProfile actual) = candidate - actual := by
  simp [indexedDeficit, sumN, initialTwoClassProfile]
  omega
theorem initialTwoClassProfile_surplus
    {candidate actual : Nat} (_hCandidate : 2 ≤ candidate)
    (_hActual : 2 ≤ actual) :
    indexedSurplus 2 (initialTwoClassProfile candidate)
      (initialTwoClassProfile actual) =
        if candidate < actual then 1 else 0 := by
  by_cases hLarger : candidate < actual
  · simp [indexedSurplus, sumN, initialTwoClassProfile, hLarger]
    omega
  · simp [indexedSurplus, sumN, initialTwoClassProfile, hLarger]
    omega
theorem initialTwoClassProfile_potential_le
    {candidate actual : Nat} (hCandidate : 2 ≤ candidate)
    (hActual : 2 ≤ actual) :
    branchingPrefixPotential candidate 2
        (indexedDeficit 2 (initialTwoClassProfile candidate)
          (initialTwoClassProfile actual))
        (indexedSurplus 2 (initialTwoClassProfile candidate)
          (initialTwoClassProfile actual)) ≤
      2 * candidate - 3 := by
  rw [initialTwoClassProfile_deficit hCandidate hActual,
    initialTwoClassProfile_surplus hCandidate hActual]
  unfold branchingPrefixPotential
  split <;> omega
structure DescendingPrefixTrace (R : Nat) where
  value : Nat → Nat
  step : ∀ h, h < R → value (h + 1) < value h
namespace DescendingPrefixTrace
theorem length_le_initial {R : Nat} (trace : DescendingPrefixTrace R) :
    R ≤ trace.value 0 := by
  have hdescent : trace.value R + R ≤ trace.value 0 := by
    have hraw := descent_add_le_after_dirty_steps
      trace.value (fun _ ↦ False) 0 R
      (by
        intro _ _ hfalse
        exact hfalse)
      (by
        intro t ht
        simpa using trace.step t ht)
    simpa using hraw
  omega
theorem length_le_bound {R B : Nat} (trace : DescendingPrefixTrace R)
    (hInitial : trace.value 0 ≤ B) : R ≤ B := by
  exact Nat.le_trans trace.length_le_initial hInitial
end DescendingPrefixTrace
structure BranchingPrefixCertificate
    (candidate actual R : Nat) where
  two_le_candidate : 2 ≤ candidate
  potential : Nat → Nat
  branching : Nat → Prop
  initial_bound : potential 0 ≤ 2 * candidate - 3
  branching_descent : ∀ h, h < R → branching h →
    potential (h + 1) < potential h
  false_nonbranching_descent : actual ≠ candidate →
    ∀ h, h < R → ¬ branching h →
      potential (h + 1) < potential h
  certificate_length : 2 * candidate - 2 ≤ R
namespace BranchingPrefixCertificate
def descendingTrace
    {candidate actual R : Nat}
    (certificate : BranchingPrefixCertificate candidate actual R)
    (hFalse : actual ≠ candidate) : DescendingPrefixTrace R where
  value := certificate.potential
  step := by
    intro h hh
    by_cases hBranch : certificate.branching h
    · exact certificate.branching_descent h hh hBranch
    · exact certificate.false_nonbranching_descent hFalse h hh hBranch
theorem sound
    {candidate actual R : Nat}
    (certificate : BranchingPrefixCertificate candidate actual R) :
    actual = candidate := by
  by_cases hEqual : actual = candidate
  · exact hEqual
  · exfalso
    let hTrace : DescendingPrefixTrace R := certificate.descendingTrace hEqual
    have hInitial : hTrace.value 0 ≤ 2 * candidate - 3 := by
      simpa [hTrace, descendingTrace] using certificate.initial_bound
    have hUpper : R ≤ 2 * candidate - 3 :=
      hTrace.length_le_bound hInitial
    have hLower := certificate.certificate_length
    have hCandidate := certificate.two_le_candidate
    omega
end BranchingPrefixCertificate
structure ExplicitBranchingPrefixCertificate
    (candidate actual R : Nat) where
  two_le_candidate : 2 ≤ candidate
  state : Nat → BranchingPrefixState candidate
  branching : Nat → Prop
  credits : ∀ h, h < R →
    BranchingPrefixState.RefinementCredits (state h) (state (h + 1))
  initial_classes : (state 0).classCount = 2
  initial_deficit : (state 0).deficit = candidate - actual
  initial_surplus : (state 0).surplus =
    if candidate < actual then 1 else 0
  branching_credit : ∀ h (hh : h < R), branching h →
    0 < (credits h hh).classCredit
  nonbranching_class_credit : ∀ h (hh : h < R), ¬ branching h →
    (credits h hh).classCredit = 0
  nonbranching_surplus_mono : ∀ h, h < R → ¬ branching h →
    (state (h + 1)).surplus ≤ (state h).surplus
  false_nonbranching_payment : actual ≠ candidate →
    ∀ h (hh : h < R), ¬ branching h →
      0 < (credits h hh).deficitCredit ∨
        (state (h + 1)).surplus < (state h).surplus
  certificate_length : 2 * candidate - 2 ≤ R
namespace ExplicitBranchingPrefixCertificate
def toAbstract
    {candidate actual R : Nat}
    (certificate : ExplicitBranchingPrefixCertificate candidate actual R) :
    BranchingPrefixCertificate candidate actual R where
  two_le_candidate := certificate.two_le_candidate
  potential := fun h ↦ (certificate.state h).value
  branching := certificate.branching
  initial_bound :=
    BranchingPrefixState.initial_value_le (certificate.state 0)
      certificate.two_le_candidate certificate.initial_classes
      certificate.initial_deficit certificate.initial_surplus
  branching_descent := by
    intro h hh hBranch
    exact (certificate.credits h hh).value_strict_of_classCredit
      (certificate.branching_credit h hh hBranch)
  false_nonbranching_descent := by
    intro hFalse h hh hNonbranch
    exact (certificate.credits h hh).value_strict_of_nonbranching_payment
      (certificate.nonbranching_class_credit h hh hNonbranch)
      (certificate.nonbranching_surplus_mono h hh hNonbranch)
      (certificate.false_nonbranching_payment hFalse h hh hNonbranch)
  certificate_length := certificate.certificate_length
theorem sound
    {candidate actual R : Nat}
    (certificate : ExplicitBranchingPrefixCertificate candidate actual R) :
    actual = candidate :=
  certificate.toAbstract.sound
end ExplicitBranchingPrefixCertificate
end DirectedCounting
end
section
namespace DirectedCounting
open scoped BigOperators
structure LocalBranchingPrefixData (candidate R : Nat) where
  two_le_candidate : 2 ≤ candidate
  classCount : Nat → Nat
  weight : (h : Nat) → Fin (classCount h) → Nat
  parent : (h : Nat) → Fin (classCount (h + 1)) → Fin (classCount h)
  weight_pos : ∀ h, h ≤ R → ∀ i, 0 < weight h i
  weight_total : ∀ h, h ≤ R → (∑ i, weight h i) = candidate
  weight_conserve : ∀ h, h < R → ∀ i,
    fiberMass (parent h) (weight (h + 1)) i = weight h i
  initial_classes : classCount 0 = 2
  certificate_length : 2 * candidate - 2 ≤ R
namespace LocalBranchingPrefixData
theorem parent_surjective
    {candidate R : Nat} (data : LocalBranchingPrefixData candidate R)
    (h : Nat) (hh : h < R) : Function.Surjective (data.parent h) := by
  intro i
  by_contra hnone
  push Not at hnone
  have hfiber : refinementFiber (data.parent h) i = ∅ := by
    ext j
    simp [refinementFiber, hnone j]
  have hconserve := data.weight_conserve h hh i
  rw [fiberMass, hfiber] at hconserve
  simp only [Finset.sum_empty] at hconserve
  have hpos := data.weight_pos h (Nat.le_of_lt hh) i
  omega
theorem parent_bijective_of_nonbranch
    {candidate R : Nat} (data : LocalBranchingPrefixData candidate R)
    (h : Nat) (hh : h < R)
    (hnonbranch : ¬ data.classCount h < data.classCount (h + 1)) :
    Function.Bijective (data.parent h) := by
  have hsurjective := data.parent_surjective h hh
  have hcardLe := Fintype.card_le_of_surjective (data.parent h) hsurjective
  have hcardEq :
      Fintype.card (Fin (data.classCount (h + 1))) =
        Fintype.card (Fin (data.classCount h)) := by
    simp only [Fintype.card_fin] at hcardLe ⊢
    omega
  exact (Fintype.bijective_iff_surjective_and_card (data.parent h)).2
    ⟨hsurjective, hcardEq⟩
noncomputable def parentEquivOfNonbranch
    {candidate R : Nat} (data : LocalBranchingPrefixData candidate R)
    (h : Nat) (hh : h < R)
    (hnonbranch : ¬ data.classCount h < data.classCount (h + 1)) :
    Fin (data.classCount (h + 1)) ≃ Fin (data.classCount h) :=
  Equiv.ofBijective (data.parent h)
    (data.parent_bijective_of_nonbranch h hh hnonbranch)
theorem weight_child_eq_of_nonbranch
    {candidate R : Nat} (data : LocalBranchingPrefixData candidate R)
    (h : Nat) (hh : h < R)
    (hnonbranch : ¬ data.classCount h < data.classCount (h + 1))
    (i : Fin (data.classCount h)) :
    data.weight (h + 1)
        ((data.parentEquivOfNonbranch h hh hnonbranch).symm i) =
      data.weight h i := by
  classical
  let e := data.parentEquivOfNonbranch h hh hnonbranch
  let child := e.symm i
  have hparentChild : data.parent h child = i := by
    exact e.apply_symm_apply i
  have hfiber : refinementFiber (data.parent h) i = {child} := by
    ext j
    simp only [refinementFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hj
      apply e.injective
      change data.parent h j = data.parent h child
      rw [hj, hparentChild]
    · rintro rfl
      exact hparentChild
  have hconserve := data.weight_conserve h hh i
  rw [fiberMass, hfiber] at hconserve
  simpa [e, child] using hconserve
end LocalBranchingPrefixData
structure LocalBranchingPrefixData.Realization
    {candidate R : Nat} (data : LocalBranchingPrefixData candidate R)
    (actual : Nat) where
  matching : (h : Nat) → Fin (data.classCount h) → Nat
  matching_pos : ∀ h, h ≤ R → ∀ i, 0 < matching h i
  matching_subconserve : ∀ h, h < R → ∀ i,
    fiberMass (data.parent h) (matching (h + 1)) i ≤ matching h i
  initial_deficit :
    crossDeficit (data.weight 0) (matching 0) = candidate - actual
  initial_surplus :
    surplusCount (data.weight 0) (matching 0) =
      if candidate < actual then 1 else 0
  false_nonbranching_descent : actual ≠ candidate →
    ∀ h, h < R →
      ¬ data.classCount h < data.classCount (h + 1) →
      crossExecutionCredit candidate
          (data.weight (h + 1)) (matching (h + 1)) <
        crossExecutionCredit candidate (data.weight h) (matching h)
namespace LocalBranchingPrefixData.Realization
variable {candidate actual R : Nat}
variable {data : LocalBranchingPrefixData candidate R}
noncomputable def refinement
    (realization : data.Realization actual) (h : Nat) (hh : h < R) :
    RefinementData (Fin (data.classCount h))
      (Fin (data.classCount (h + 1))) where
  parent := data.parent h
  yOld := data.weight h
  zOld := realization.matching h
  yNew := data.weight (h + 1)
  zNew := realization.matching (h + 1)
  yOld_pos := data.weight_pos h (Nat.le_of_lt hh)
  zOld_pos := realization.matching_pos h (Nat.le_of_lt hh)
  yNew_pos := data.weight_pos (h + 1) (Nat.succ_le_iff.mpr hh)
  zNew_pos := realization.matching_pos (h + 1) (Nat.succ_le_iff.mpr hh)
  y_conserve := data.weight_conserve h hh
  z_subconserve := realization.matching_subconserve h hh
noncomputable def frontierState
    (realization : data.Realization actual) (h : Nat) :
    BranchingPrefixState candidate := by
  by_cases hh : h ≤ R
  · exact
      { classCount := data.classCount h
        deficit := crossDeficit (data.weight h) (realization.matching h)
        surplus := surplusCount (data.weight h) (realization.matching h)
        classCount_le := by
          have hcard := card_le_sum_of_pos (data.weight h)
            (data.weight_pos h hh)
          simpa [data.weight_total h hh] using hcard
        deficit_le := by
          have hdeficit := crossDeficit_le_sum_sub_card_of_pos
            (data.weight h) (realization.matching h)
            (data.weight_pos h hh) (realization.matching_pos h hh)
          simpa [data.weight_total h hh] using hdeficit }
  · exact
      { classCount := 1
        deficit := 0
        surplus := 0
        classCount_le := by
          have hcandidate := data.two_le_candidate
          omega
        deficit_le := Nat.zero_le _ }
noncomputable def frontierCredits
    (realization : data.Realization actual) (h : Nat) (hh : h < R) :
    BranchingPrefixState.RefinementCredits
      (realization.frontierState h)
      (realization.frontierState (h + 1)) := by
  let step := realization.refinement h hh
  exact
    { classCredit := step.classRefinementCredit
      deficitCredit := step.deficitRefinementCredit
      class_update := by
        simpa [frontierState, Nat.le_of_lt hh, Nat.succ_le_iff.mpr hh,
          step, refinement] using step.classCount_update
      deficit_update := by
        simpa [frontierState, Nat.le_of_lt hh, Nat.succ_le_iff.mpr hh,
          step, refinement] using step.crossDeficit_update
      surplus_growth := by
        simpa [frontierState, Nat.le_of_lt hh, Nat.succ_le_iff.mpr hh,
          step, refinement] using
          step.surplus_growth_by_refinementCredits }
theorem classCredit_pos_of_branch
    (realization : data.Realization actual) (h : Nat) (hh : h < R)
    (hbranch : data.classCount h < data.classCount (h + 1)) :
    0 < (realization.frontierCredits h hh).classCredit := by
  change 0 < Fintype.card (Fin (data.classCount (h + 1))) -
    Fintype.card (Fin (data.classCount h))
  simp only [Fintype.card_fin]
  omega
theorem classCredit_eq_zero_of_nonbranch
    (realization : data.Realization actual) (h : Nat) (hh : h < R)
    (hnonbranch : ¬ data.classCount h < data.classCount (h + 1)) :
    (realization.frontierCredits h hh).classCredit = 0 := by
  have hmono := (realization.refinement h hh).classCount_mono
  change Fintype.card (Fin (data.classCount (h + 1))) -
    Fintype.card (Fin (data.classCount h)) = 0
  simp only [Fintype.card_fin] at hmono ⊢
  omega
theorem surplus_mono_of_nonbranch
    (realization : data.Realization actual) (h : Nat) (hh : h < R)
    (hnonbranch : ¬ data.classCount h < data.classCount (h + 1)) :
    (realization.frontierState (h + 1)).surplus ≤
      (realization.frontierState h).surplus := by
  have hclasses := (realization.refinement h hh).classCount_mono
  have hsurplus :
      surplusCount (data.weight (h + 1)) (realization.matching (h + 1)) +
          data.classCount h ≤
        surplusCount (data.weight h) (realization.matching h) +
          data.classCount (h + 1) := by
    simpa [refinement] using
      (realization.refinement h hh).surplus_refinement_inequality
  simp only [Fintype.card_fin] at hclasses
  simp only [frontierState, Nat.le_of_lt hh, Nat.succ_le_iff.mpr hh,
    ↓reduceDIte]
  omega
theorem payment_of_credit_strict_of_nonbranch
    (realization : data.Realization actual) (h : Nat) (hh : h < R)
    (hnonbranch : ¬ data.classCount h < data.classCount (h + 1))
    (hstrict :
      crossExecutionCredit candidate
          (data.weight (h + 1)) (realization.matching (h + 1)) <
        crossExecutionCredit candidate
          (data.weight h) (realization.matching h)) :
    crossDeficit (data.weight h) (realization.matching h) <
        crossDeficit (data.weight (h + 1))
          (realization.matching (h + 1)) ∨
      surplusCount (data.weight (h + 1))
          (realization.matching (h + 1)) <
        surplusCount (data.weight h) (realization.matching h) := by
  have hclasses := (realization.refinement h hh).classCount_mono
  simp only [Fintype.card_fin] at hclasses
  have hclassEq : data.classCount (h + 1) = data.classCount h := by
    omega
  have hdeficitMono := (realization.refinement h hh).crossDeficit_mono
  have hsurplusMono := realization.surplus_mono_of_nonbranch h hh hnonbranch
  simp only [frontierState, Nat.le_of_lt hh, Nat.succ_le_iff.mpr hh,
    ↓reduceDIte] at hsurplusMono
  by_cases hdeficit :
      crossDeficit (data.weight h) (realization.matching h) <
        crossDeficit (data.weight (h + 1))
          (realization.matching (h + 1))
  · exact Or.inl hdeficit
  · right
    by_contra hsurplus
    have hdeficitEq :
        crossDeficit (data.weight h) (realization.matching h) =
          crossDeficit (data.weight (h + 1))
            (realization.matching (h + 1)) := by
      simpa [refinement] using Nat.le_antisymm
        hdeficitMono (Nat.le_of_not_gt hdeficit)
    have hsurplusEq :
        surplusCount (data.weight (h + 1))
            (realization.matching (h + 1)) =
          surplusCount (data.weight h) (realization.matching h) := by
      exact Nat.le_antisymm hsurplusMono (Nat.le_of_not_gt hsurplus)
    unfold crossExecutionCredit at hstrict
    simp only [Fintype.card_fin, hclassEq, hdeficitEq, hsurplusEq] at hstrict
    omega
noncomputable def toExplicitCertificate
    (realization : data.Realization actual) :
    ExplicitBranchingPrefixCertificate candidate actual R where
  two_le_candidate := data.two_le_candidate
  state := realization.frontierState
  branching := fun h ↦ data.classCount h < data.classCount (h + 1)
  credits := fun h hh ↦ realization.frontierCredits h hh
  initial_classes := by
    simpa [frontierState] using data.initial_classes
  initial_deficit := by
    simpa [frontierState] using realization.initial_deficit
  initial_surplus := by
    simpa [frontierState] using realization.initial_surplus
  branching_credit := by
    intro h hh hbranch
    exact realization.classCredit_pos_of_branch h hh hbranch
  nonbranching_class_credit := by
    intro h hh hnonbranch
    exact realization.classCredit_eq_zero_of_nonbranch h hh hnonbranch
  nonbranching_surplus_mono := by
    intro h hh hnonbranch
    exact realization.surplus_mono_of_nonbranch h hh hnonbranch
  false_nonbranching_payment := by
    intro hfalse h _hh hnonbranch
    have hstrict := realization.false_nonbranching_descent
      hfalse h _hh hnonbranch
    rcases realization.payment_of_credit_strict_of_nonbranch
        h _hh hnonbranch hstrict with
      hdeficit | hsurplus
    · left
      change 0 < crossDeficit (data.weight (h + 1))
          (realization.matching (h + 1)) -
        crossDeficit (data.weight h) (realization.matching h)
      omega
    · right
      simpa [frontierState, Nat.le_of_lt _hh, Nat.succ_le_iff.mpr _hh]
        using hsurplus
  certificate_length := data.certificate_length
theorem sound (realization : data.Realization actual) :
    actual = candidate :=
  realization.toExplicitCertificate.sound
end LocalBranchingPrefixData.Realization
end DirectedCounting
end
section
namespace DirectedCounting
structure BranchAwarePrefixWitness (candidate R : Nat) where
  classCount : Nat → Nat
  parent : (h : Nat) → Fin (classCount (h + 1)) → Fin (classCount h)
  degree : (h : Nat) → Fin (classCount (h + 1)) → Nat
  redMultiplicity : (h : Nat) →
    Fin (classCount h) → Fin (classCount (h + 1)) → Nat
  leader : (h : Nat) → Fin (classCount h)
  weight : (h : Nat) → Fin (classCount h) → Nat
namespace BranchAwarePrefixWitness
variable {candidate R : Nat} (W : BranchAwarePrefixWitness candidate R)
def blackFiberMass (h : Nat) (i : Fin (W.classCount h)) : Nat :=
  ∑ j : Fin (W.classCount (h + 1)),
    if W.parent h j = i then W.weight (h + 1) j else 0
theorem blackFiberMass_eq_fiberMass (h : Nat)
    (i : Fin (W.classCount h)) :
    W.blackFiberMass h i =
      fiberMass (W.parent h) (W.weight (h + 1)) i := by
  unfold blackFiberMass fiberMass refinementFiber
  rw [Finset.sum_filter]
def redRowMass (h : Nat) (i : Fin (W.classCount h)) : Nat :=
  ∑ j : Fin (W.classCount (h + 1)),
    W.redMultiplicity h i j * W.weight (h + 1) j
def emittedFiberMass (h : Nat) (i : Fin (W.classCount h)) : Nat :=
  ∑ j : Fin (W.classCount (h + 1)),
    if W.parent h j = i then
      W.degree h j * W.weight (h + 1) j
    else 0
def contractedSupport (h : Nat)
    (source target : Fin (W.classCount h)) : Bool :=
  decide (∃ j : Fin (W.classCount (h + 1)),
    W.parent h j = target ∧ 0 < W.redMultiplicity h source j)
def parentSurjectiveAt (h : Nat) : Prop :=
  ∀ i : Fin (W.classCount h),
    ∃ j : Fin (W.classCount (h + 1)), W.parent h j = i
instance (h : Nat) : Decidable (W.parentSurjectiveAt h) := by
  unfold parentSurjectiveAt
  infer_instance
def blackConservesAt (h : Nat) : Prop :=
  ∀ i : Fin (W.classCount h),
    W.blackFiberMass h i = W.weight h i
instance (h : Nat) : Decidable (W.blackConservesAt h) := by
  unfold blackConservesAt
  infer_instance
def nonbranchingAt (h : Nat) : Prop :=
  W.classCount (h + 1) = W.classCount h
instance (h : Nat) : Decidable (W.nonbranchingAt h) := by
  unfold nonbranchingAt
  infer_instance
def anchorValidAt (h : Nat) : Prop :=
  (∀ j : Fin (W.classCount (h + 1)), 0 < W.degree h j) ∧
  strongConnectivityCheck (W.contractedSupport h) = true ∧
  ∀ i : Fin (W.classCount h),
    W.redRowMass h i = W.emittedFiberMass h i
instance (h : Nat) : Decidable (W.anchorValidAt h) := by
  unfold anchorValidAt
  infer_instance
structure Valid : Prop where
  two_le_candidate : 2 ≤ candidate
  certificate_length : 2 * candidate - 2 ≤ R
  initial_class_count : W.classCount 0 = 2
  initial_mass : (∑ i : Fin (W.classCount 0), W.weight 0 i) = candidate
  positive : ∀ h : Fin (R + 1),
    ∀ i : Fin (W.classCount h.1), 0 < W.weight h.1 i
  leader_weight : ∀ h : Fin (R + 1), W.weight h.1 (W.leader h.1) = 1
  parent_surjective : ∀ h : Fin R, W.parentSurjectiveAt h.1
  leader_preserved : ∀ h : Fin R,
    W.parent h.1 (W.leader (h.1 + 1)) = W.leader h.1
  black_conservation : ∀ h : Fin R, W.blackConservesAt h.1
  anchors : ∀ h : Fin R, W.nonbranchingAt h.1 → W.anchorValidAt h.1
def validRaw : Prop :=
  2 ≤ candidate ∧
  2 * candidate - 2 ≤ R ∧
  W.classCount 0 = 2 ∧
  (∑ i : Fin (W.classCount 0), W.weight 0 i) = candidate ∧
  (∀ h : Fin (R + 1),
    ∀ i : Fin (W.classCount h.1), 0 < W.weight h.1 i) ∧
  (∀ h : Fin (R + 1), W.weight h.1 (W.leader h.1) = 1) ∧
  (∀ h : Fin R, W.parentSurjectiveAt h.1) ∧
  (∀ h : Fin R,
    W.parent h.1 (W.leader (h.1 + 1)) = W.leader h.1) ∧
  (∀ h : Fin R, W.blackConservesAt h.1) ∧
  (∀ h : Fin R, W.nonbranchingAt h.1 → W.anchorValidAt h.1)
instance : Decidable W.validRaw := by
  unfold validRaw
  infer_instance
theorem validRaw_iff : W.validRaw ↔ W.Valid := by
  constructor
  · rintro ⟨hcandidate, hlength, hclasses, hmass, hpositive,
      hleader, hsurjective, hleaderParent, hconserve, hanchors⟩
    exact
      { two_le_candidate := hcandidate
        certificate_length := hlength
        initial_class_count := hclasses
        initial_mass := hmass
        positive := hpositive
        leader_weight := hleader
        parent_surjective := hsurjective
        leader_preserved := hleaderParent
        black_conservation := hconserve
        anchors := hanchors }
  · intro h
    exact ⟨h.two_le_candidate, h.certificate_length,
      h.initial_class_count, h.initial_mass, h.positive, h.leader_weight,
      h.parent_surjective, h.leader_preserved, h.black_conservation,
      h.anchors⟩
def check : Bool := decide W.validRaw
theorem check_eq_true_iff : W.check = true ↔ W.Valid := by
  rw [check, decide_eq_true_eq, W.validRaw_iff]
theorem valid_of_check (hcheck : W.check = true) : W.Valid :=
  W.check_eq_true_iff.mp hcheck
theorem weight_total_step (h : Nat) (hconserve : W.blackConservesAt h) :
    (∑ i : Fin (W.classCount h), W.weight h i) =
      ∑ j : Fin (W.classCount (h + 1)), W.weight (h + 1) j := by
  calc
    (∑ i : Fin (W.classCount h), W.weight h i) =
        ∑ i : Fin (W.classCount h), W.blackFiberMass h i := by
          apply Finset.sum_congr rfl
          intro i _hi
          exact (hconserve i).symm
    _ = ∑ j : Fin (W.classCount (h + 1)), W.weight (h + 1) j := by
      simp only [blackFiberMass]
      rw [Finset.sum_comm]
      simp
theorem weight_total_of_valid (valid : W.Valid) (h : Nat) (hh : h ≤ R) :
    (∑ i : Fin (W.classCount h), W.weight h i) = candidate := by
  induction h with
  | zero => exact valid.initial_mass
  | succ h ih =>
      have hhR : h < R := by omega
      have hstep := W.weight_total_step h
        (valid.black_conservation ⟨h, hhR⟩)
      rw [← hstep]
      exact ih (by omega)
def toLocalBranchingPrefixData (valid : W.Valid) :
    LocalBranchingPrefixData candidate R where
  two_le_candidate := valid.two_le_candidate
  classCount := W.classCount
  weight := W.weight
  parent := W.parent
  weight_pos := by
    intro h hh i
    exact valid.positive ⟨h, Nat.lt_succ_iff.mpr hh⟩ i
  weight_total := by
    intro h hh
    exact W.weight_total_of_valid valid h hh
  weight_conserve := by
    intro h hh i
    rw [← W.blackFiberMass_eq_fiberMass h i]
    exact valid.black_conservation ⟨h, hh⟩ i
  initial_classes := valid.initial_class_count
  certificate_length := valid.certificate_length
def branchingAt (h : Nat) : Prop :=
  W.classCount h < W.classCount (h + 1)
end BranchAwarePrefixWitness
end DirectedCounting
end
section
namespace DirectedCounting
open scoped BigOperators
theorem fiberMass_comp
    {Old Middle Leaf : Type*}
    [Fintype Middle] [Fintype Leaf]
    [DecidableEq Old] [DecidableEq Middle]
    (parent : Middle → Old) (child : Leaf → Middle)
    (mass : Leaf → ℕ) (i : Old) :
    fiberMass parent (fun j ↦ fiberMass child mass j) i =
      fiberMass (parent ∘ child) mass i := by
  classical
  unfold fiberMass refinementFiber
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr
  · ext l
    simp [Function.comp_apply]
  · intro l _hl
    rfl
namespace CanonicalFiberCompletion
variable {anchorCount leafCount : Nat}
def canonicalLeaf
    (ancestor : Fin leafCount → Fin anchorCount)
    (covered : Function.Surjective ancestor)
    (a : Fin anchorCount) : Fin leafCount :=
  (refinementFiber ancestor a).min' (by
    obtain ⟨l, hl⟩ := covered a
    exact ⟨l, by simp [refinementFiber, hl]⟩)
theorem canonicalLeaf_mem
    (ancestor : Fin leafCount → Fin anchorCount)
    (covered : Function.Surjective ancestor)
    (a : Fin anchorCount) :
    canonicalLeaf ancestor covered a ∈ refinementFiber ancestor a := by
  exact Finset.min'_mem _ _
theorem ancestor_canonicalLeaf
    (ancestor : Fin leafCount → Fin anchorCount)
    (covered : Function.Surjective ancestor)
    (a : Fin anchorCount) :
    ancestor (canonicalLeaf ancestor covered a) = a := by
  simpa [refinementFiber] using canonicalLeaf_mem ancestor covered a
def terminalWeight
    (ancestor : Fin leafCount → Fin anchorCount)
    (covered : Function.Surjective ancestor)
    (anchorWeight : Fin anchorCount → Nat)
    (l : Fin leafCount) : Nat :=
  1 + if l = canonicalLeaf ancestor covered (ancestor l) then
    anchorWeight (ancestor l) - (refinementFiber ancestor (ancestor l)).card
  else 0
theorem terminalWeight_pos
    (ancestor : Fin leafCount → Fin anchorCount)
    (covered : Function.Surjective ancestor)
    (anchorWeight : Fin anchorCount → Nat)
    (l : Fin leafCount) :
    0 < terminalWeight ancestor covered anchorWeight l := by
  unfold terminalWeight
  omega
theorem fiberMass_terminalWeight
    (ancestor : Fin leafCount → Fin anchorCount)
    (covered : Function.Surjective ancestor)
    (anchorWeight : Fin anchorCount → Nat)
    (capacity : ∀ a,
      (refinementFiber ancestor a).card ≤ anchorWeight a)
    (a : Fin anchorCount) :
    fiberMass ancestor
        (terminalWeight ancestor covered anchorWeight) a =
      anchorWeight a := by
  classical
  let F := refinementFiber ancestor a
  let c := canonicalLeaf ancestor covered a
  have hcF : c ∈ F := by
    exact canonicalLeaf_mem ancestor covered a
  have hcapacity : F.card ≤ anchorWeight a := capacity a
  unfold fiberMass
  change (∑ l ∈ F, terminalWeight ancestor covered anchorWeight l) =
    anchorWeight a
  calc
    (∑ l ∈ F, terminalWeight ancestor covered anchorWeight l) =
        ∑ l ∈ F,
          (1 + if l = c then anchorWeight a - F.card else 0) := by
            apply Finset.sum_congr rfl
            intro l hl
            have hal : ancestor l = a := by
              simpa [F, refinementFiber] using hl
            simp only [terminalWeight, hal]
            rfl
    _ = F.card + (anchorWeight a - F.card) := by
      rw [Finset.sum_add_distrib]
      simp [hcF]
    _ = anchorWeight a := by omega
theorem capacity_of_positive_conservation
    (ancestor : Fin leafCount → Fin anchorCount)
    (anchorWeight : Fin anchorCount → Nat)
    (leafWeight : Fin leafCount → Nat)
    (positive : ∀ l, 0 < leafWeight l)
    (conserve : ∀ a, fiberMass ancestor leafWeight a = anchorWeight a)
    (a : Fin anchorCount) :
    (refinementFiber ancestor a).card ≤ anchorWeight a := by
  let F := refinementFiber ancestor a
  have hpoint : ∀ l ∈ F, 1 ≤ leafWeight l := by
    intro l _hl
    exact Nat.succ_le_iff.mpr (positive l)
  calc
    F.card = ∑ _l ∈ F, 1 := by simp
    _ ≤ ∑ l ∈ F, leafWeight l :=
      Finset.sum_le_sum hpoint
    _ = fiberMass ancestor leafWeight a := by
      rfl
    _ = anchorWeight a := conserve a
theorem exists_positive_conservation_iff
    (ancestor : Fin leafCount → Fin anchorCount)
    (covered : Function.Surjective ancestor)
    (anchorWeight : Fin anchorCount → Nat) :
    (∃ leafWeight : Fin leafCount → Nat,
        (∀ l, 0 < leafWeight l) ∧
        ∀ a, fiberMass ancestor leafWeight a = anchorWeight a) ↔
      ∀ a, (refinementFiber ancestor a).card ≤ anchorWeight a := by
  constructor
  · rintro ⟨leafWeight, positive, conserve⟩ a
    exact capacity_of_positive_conservation ancestor anchorWeight leafWeight
      positive conserve a
  · intro capacity
    exact ⟨terminalWeight ancestor covered anchorWeight,
      terminalWeight_pos ancestor covered anchorWeight,
      fiberMass_terminalWeight ancestor covered anchorWeight capacity⟩
end CanonicalFiberCompletion
structure IntegralAnchorInstance (q : Nat) where
  degree : Fin q → Nat
  multiplicity : Fin q → Fin q → Nat
  leader : Fin q
namespace IntegralAnchorInstance
variable {q : Nat} (A : IntegralAnchorInstance q)
def support (i j : Fin q) : Bool := decide (0 < A.multiplicity i j)
structure Output (q candidate : Nat) where
  weight : Fin q → Nat
variable {candidate : Nat} (output : Output q candidate)
structure Valid : Prop where
  degree_pos : ∀ i, 0 < A.degree i
  support_strongly_connected : strongConnectivityCheck A.support = true
  weight_pos : ∀ i, 0 < output.weight i
  total : (∑ i, output.weight i) = candidate
  leader_weight : output.weight A.leader = 1
  balance : ∀ i,
    (∑ j, A.multiplicity i j * output.weight j) =
      A.degree i * output.weight i
def validRaw : Prop :=
  (∀ i, 0 < A.degree i) ∧
  strongConnectivityCheck A.support = true ∧
  (∀ i, 0 < output.weight i) ∧
  (∑ i, output.weight i) = candidate ∧
  output.weight A.leader = 1 ∧
  ∀ i, (∑ j, A.multiplicity i j * output.weight j) =
    A.degree i * output.weight i
instance : Decidable (A.validRaw output) := by
  unfold validRaw
  infer_instance
theorem validRaw_iff : A.validRaw output ↔ A.Valid output := by
  constructor
  · rintro ⟨hdegree, hsc, hpositive, htotal, hleader, hbalance⟩
    exact ⟨hdegree, hsc, hpositive, htotal, hleader, hbalance⟩
  · intro h
    exact ⟨h.degree_pos, h.support_strongly_connected, h.weight_pos,
      h.total, h.leader_weight, h.balance⟩
def check : Bool := decide (A.validRaw output)
theorem check_eq_true_iff : A.check output = true ↔ A.Valid output := by
  rw [check, decide_eq_true_eq, A.validRaw_iff]
end IntegralAnchorInstance
structure TrailingBranchSuffix (R : Nat) where
  classCount : Nat → Nat
  parent : (h : Nat) → Fin (classCount (h + 1)) → Fin (classCount h)
  terminalAncestor : (h : Nat) →
    Fin (classCount R) → Fin (classCount h)
  terminal_identity : terminalAncestor R = id
  terminal_step : ∀ h, h < R → ∀ l,
    parent h (terminalAncestor (h + 1) l) = terminalAncestor h l
  terminal_covered : ∀ h, h ≤ R →
    Function.Surjective (terminalAncestor h)
  all_branching : ∀ h, h < R → classCount h < classCount (h + 1)
namespace TrailingBranchSuffix
variable {R : Nat} (S : TrailingBranchSuffix R)
variable {candidate : Nat}
def terminalFiber (h : Nat) (i : Fin (S.classCount h)) :
    Finset (Fin (S.classCount R)) :=
  refinementFiber (S.terminalAncestor h) i
def AnchorCapacity (anchorWeight : Fin (S.classCount 0) → Nat) : Prop :=
  ∀ i, (S.terminalFiber 0 i).card ≤ anchorWeight i
instance (anchorWeight : Fin (S.classCount 0) → Nat) :
    Decidable (S.AnchorCapacity anchorWeight) := by
  unfold AnchorCapacity terminalFiber
  infer_instance
def anchorCapacityCheck
    (anchorWeight : Fin (S.classCount 0) → Nat) : Bool :=
  decide (S.AnchorCapacity anchorWeight)
theorem anchorCapacityCheck_eq_true_iff
    (anchorWeight : Fin (S.classCount 0) → Nat) :
    S.anchorCapacityCheck anchorWeight = true ↔
      S.AnchorCapacity anchorWeight := by
  simp [anchorCapacityCheck]
theorem anchorCovered : Function.Surjective (S.terminalAncestor 0) :=
  S.terminal_covered 0 (Nat.zero_le R)
def canonicalTerminalWeight
    (anchorWeight : Fin (S.classCount 0) → Nat) :
    Fin (S.classCount R) → Nat :=
  CanonicalFiberCompletion.terminalWeight
    (S.terminalAncestor 0) S.anchorCovered anchorWeight
def backwardWeight
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (h : Nat) (i : Fin (S.classCount h)) : Nat :=
  fiberMass (S.terminalAncestor h) (S.canonicalTerminalWeight anchorWeight) i
theorem canonicalTerminalWeight_pos
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (l : Fin (S.classCount R)) :
    0 < S.canonicalTerminalWeight anchorWeight l := by
  exact CanonicalFiberCompletion.terminalWeight_pos
    (S.terminalAncestor 0) S.anchorCovered anchorWeight l
theorem backwardWeight_zero
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (capacity : S.AnchorCapacity anchorWeight)
    (i : Fin (S.classCount 0)) :
    S.backwardWeight anchorWeight 0 i = anchorWeight i := by
  exact CanonicalFiberCompletion.fiberMass_terminalWeight
    (S.terminalAncestor 0) S.anchorCovered anchorWeight capacity i
theorem backwardWeight_terminal
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (l : Fin (S.classCount R)) :
    S.backwardWeight anchorWeight R l =
      S.canonicalTerminalWeight anchorWeight l := by
  unfold backwardWeight
  rw [S.terminal_identity]
  have hfiber :
      refinementFiber (id : Fin (S.classCount R) → Fin (S.classCount R)) l =
        {l} := by
    ext x
    simp [refinementFiber]
  rw [fiberMass, hfiber]
  simp
theorem backwardWeight_pos
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (h : Nat) (hh : h ≤ R) (i : Fin (S.classCount h)) :
    0 < S.backwardWeight anchorWeight h i := by
  obtain ⟨l, hl⟩ := S.terminal_covered h hh i
  unfold backwardWeight fiberMass
  apply Finset.sum_pos'
  · exact fun _l _hl ↦ Nat.zero_le _
  · refine ⟨l, ?_, S.canonicalTerminalWeight_pos anchorWeight l⟩
    simp [refinementFiber, hl]
theorem backwardWeight_conserve
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (h : Nat) (hh : h < R) (i : Fin (S.classCount h)) :
    fiberMass (S.parent h) (S.backwardWeight anchorWeight (h + 1)) i =
      S.backwardWeight anchorWeight h i := by
  unfold backwardWeight
  rw [fiberMass_comp]
  unfold fiberMass refinementFiber
  apply Finset.sum_congr
  · ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    rw [S.terminal_step h hh l]
  · intro l _hl
    rfl
theorem parent_surjective
    (h : Nat) (hh : h < R) : Function.Surjective (S.parent h) := by
  intro i
  obtain ⟨l, hl⟩ := S.terminal_covered h (Nat.le_of_lt hh) i
  refine ⟨S.terminalAncestor (h + 1) l, ?_⟩
  rw [S.terminal_step h hh l, hl]
theorem backwardWeight_total
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (capacity : S.AnchorCapacity anchorWeight)
    (h : Nat) (hh : h ≤ R) :
    (∑ i : Fin (S.classCount h), S.backwardWeight anchorWeight h i) =
      ∑ i : Fin (S.classCount 0), anchorWeight i := by
  calc
    (∑ i : Fin (S.classCount h), S.backwardWeight anchorWeight h i) =
        ∑ l : Fin (S.classCount R), S.canonicalTerminalWeight anchorWeight l := by
      let step : RefinementData (Fin (S.classCount h))
          (Fin (S.classCount R)) :=
        { parent := S.terminalAncestor h
          yOld := S.backwardWeight anchorWeight h
          zOld := S.backwardWeight anchorWeight h
          yNew := S.canonicalTerminalWeight anchorWeight
          zNew := S.canonicalTerminalWeight anchorWeight
          yOld_pos := S.backwardWeight_pos anchorWeight h hh
          zOld_pos := S.backwardWeight_pos anchorWeight h hh
          yNew_pos := S.canonicalTerminalWeight_pos anchorWeight
          zNew_pos := S.canonicalTerminalWeight_pos anchorWeight
          y_conserve := fun i ↦ rfl
          z_subconserve := fun i ↦ Nat.le_refl _ }
      exact step.referenceMass_eq.symm
    _ = ∑ i : Fin (S.classCount 0), S.backwardWeight anchorWeight 0 i := by
      let step : RefinementData (Fin (S.classCount 0))
          (Fin (S.classCount R)) :=
        { parent := S.terminalAncestor 0
          yOld := S.backwardWeight anchorWeight 0
          zOld := S.backwardWeight anchorWeight 0
          yNew := S.canonicalTerminalWeight anchorWeight
          zNew := S.canonicalTerminalWeight anchorWeight
          yOld_pos := S.backwardWeight_pos anchorWeight 0 (Nat.zero_le R)
          zOld_pos := S.backwardWeight_pos anchorWeight 0 (Nat.zero_le R)
          yNew_pos := S.canonicalTerminalWeight_pos anchorWeight
          zNew_pos := S.canonicalTerminalWeight_pos anchorWeight
          y_conserve := fun i ↦ rfl
          z_subconserve := fun i ↦ Nat.le_refl _ }
      exact step.referenceMass_eq
    _ = ∑ i : Fin (S.classCount 0), anchorWeight i := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact S.backwardWeight_zero anchorWeight capacity i
theorem exists_terminal_completion_iff
    (anchorWeight : Fin (S.classCount 0) → Nat) :
    (∃ terminalWeight : Fin (S.classCount R) → Nat,
        (∀ l, 0 < terminalWeight l) ∧
        ∀ i, fiberMass (S.terminalAncestor 0) terminalWeight i =
          anchorWeight i) ↔
      S.AnchorCapacity anchorWeight := by
  exact CanonicalFiberCompletion.exists_positive_conservation_iff
    (S.terminalAncestor 0) S.anchorCovered anchorWeight
def lastAnchorCompletionCheck
    (A : IntegralAnchorInstance (S.classCount 0))
    (output : IntegralAnchorInstance.Output (S.classCount 0) candidate) :
    Bool :=
  A.check output && S.anchorCapacityCheck output.weight
theorem lastAnchorCompletionCheck_eq_true_iff
    (A : IntegralAnchorInstance (S.classCount 0))
    (output : IntegralAnchorInstance.Output (S.classCount 0) candidate) :
    S.lastAnchorCompletionCheck A output = true ↔
      A.Valid output ∧ S.AnchorCapacity output.weight := by
  simp [lastAnchorCompletionCheck,
    IntegralAnchorInstance.check_eq_true_iff,
    S.anchorCapacityCheck_eq_true_iff]
theorem accepted_completion_properties
    (A : IntegralAnchorInstance (S.classCount 0))
    (output : IntegralAnchorInstance.Output (S.classCount 0) candidate)
    (accepted : S.lastAnchorCompletionCheck A output = true) :
    (∀ h, h ≤ R → ∀ i,
      0 < S.backwardWeight output.weight h i) ∧
    (∀ h, h < R → ∀ i,
      fiberMass (S.parent h) (S.backwardWeight output.weight (h + 1)) i =
        S.backwardWeight output.weight h i) ∧
    (∀ i, S.backwardWeight output.weight 0 i = output.weight i) ∧
    (∑ i, S.backwardWeight output.weight 0 i) = candidate := by
  have recognized := (S.lastAnchorCompletionCheck_eq_true_iff A output).mp
    accepted
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hh i
    exact S.backwardWeight_pos output.weight h hh i
  · intro h hh i
    exact S.backwardWeight_conserve output.weight h hh i
  · intro i
    exact S.backwardWeight_zero output.weight recognized.2 i
  · calc
      (∑ i, S.backwardWeight output.weight 0 i) =
          ∑ i, output.weight i := by
            apply Finset.sum_congr rfl
            intro i _hi
            exact S.backwardWeight_zero output.weight recognized.2 i
      _ = candidate := recognized.1.total
def toBranchAwarePrefixWitness
    (candidate : Nat)
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (degree : (h : Nat) → Fin (S.classCount (h + 1)) → Nat)
    (redMultiplicity : (h : Nat) →
      Fin (S.classCount h) → Fin (S.classCount (h + 1)) → Nat)
    (leader : (h : Nat) → Fin (S.classCount h)) :
    BranchAwarePrefixWitness candidate R where
  classCount := S.classCount
  parent := S.parent
  degree := degree
  redMultiplicity := redMultiplicity
  leader := leader
  weight := S.backwardWeight anchorWeight
theorem toBranchAwarePrefixWitness_weight_pos
    (candidate : Nat)
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (degree : (h : Nat) → Fin (S.classCount (h + 1)) → Nat)
    (redMultiplicity : (h : Nat) →
      Fin (S.classCount h) → Fin (S.classCount (h + 1)) → Nat)
    (leader : (h : Nat) → Fin (S.classCount h))
    (h : Nat) (hh : h ≤ R) (i : Fin (S.classCount h)) :
    0 < (S.toBranchAwarePrefixWitness candidate anchorWeight degree
      redMultiplicity leader).weight h i := by
  exact S.backwardWeight_pos anchorWeight h hh i
theorem toBranchAwarePrefixWitness_blackConservesAt
    (candidate : Nat)
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (degree : (h : Nat) → Fin (S.classCount (h + 1)) → Nat)
    (redMultiplicity : (h : Nat) →
      Fin (S.classCount h) → Fin (S.classCount (h + 1)) → Nat)
    (leader : (h : Nat) → Fin (S.classCount h))
    (h : Nat) (hh : h < R) :
    (S.toBranchAwarePrefixWitness candidate anchorWeight degree
      redMultiplicity leader).blackConservesAt h := by
  intro i
  rw [(S.toBranchAwarePrefixWitness candidate anchorWeight degree
    redMultiplicity leader).blackFiberMass_eq_fiberMass]
  exact S.backwardWeight_conserve anchorWeight h hh i
theorem toBranchAwarePrefixWitness_parentSurjectiveAt
    (candidate : Nat)
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (degree : (h : Nat) → Fin (S.classCount (h + 1)) → Nat)
    (redMultiplicity : (h : Nat) →
      Fin (S.classCount h) → Fin (S.classCount (h + 1)) → Nat)
    (leader : (h : Nat) → Fin (S.classCount h))
    (h : Nat) (hh : h < R) :
    (S.toBranchAwarePrefixWitness candidate anchorWeight degree
      redMultiplicity leader).parentSurjectiveAt h := by
  exact S.parent_surjective h hh
theorem toBranchAwarePrefixWitness_branchingAt
    (candidate : Nat)
    (anchorWeight : Fin (S.classCount 0) → Nat)
    (degree : (h : Nat) → Fin (S.classCount (h + 1)) → Nat)
    (redMultiplicity : (h : Nat) →
      Fin (S.classCount h) → Fin (S.classCount (h + 1)) → Nat)
    (leader : (h : Nat) → Fin (S.classCount h))
    (h : Nat) (hh : h < R) :
    (S.toBranchAwarePrefixWitness candidate anchorWeight degree
      redMultiplicity leader).branchingAt h := by
  exact S.all_branching h hh
end TrailingBranchSuffix
end DirectedCounting
end
section
open scoped BigOperators
namespace DirectedCounting
section RationalMatrix
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem eigenvector_proportional_of_stronglyConnected
    (M : ι → ι → ℚ) (d y x : ι → ℚ)
    (hM : ∀ i j, 0 ≤ M i j)
    (hsc : StronglyConnected (fun i j ↦ 0 < M i j))
    (hy : ∀ i, 0 < y i)
    (hyEig : ∀ i, ∑ j, M i j * y j = d i * y i)
    (hxEig : ∀ i, ∑ j, M i j * x j = d i * x i) :
    ∃ c : ℚ, ∀ i, x i = c * y i := by
  classical
  let ratio : ι → ℚ := fun i ↦ x i / y i
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ ratio Finset.univ_nonempty
  let m : ℚ := ratio k
  have hratio_le : ∀ i, ratio i ≤ m := by
    intro i
    exact hk i (Finset.mem_univ i)
  have hy_ne : ∀ i, y i ≠ 0 := fun i ↦ (hy i).ne'
  have hrecover : ∀ i, y i * ratio i = x i := by
    intro i
    dsimp only [ratio]
    exact mul_div_cancel₀ (x i) (hy_ne i)
  have hratio_eq : ∀ i, ratio i = m := by
    by_contra hnot
    simp only [not_forall] at hnot
    obtain ⟨outside, houtside⟩ := hnot
    let Q : Set ι := {i | ratio i = m}
    have hQ : ∃ i, i ∈ Q := by
      refine ⟨k, ?_⟩
      change ratio k = m
      rfl
    have hproper : ∃ i, i ∉ Q := by
      refine ⟨outside, ?_⟩
      change ratio outside ≠ m
      exact houtside
    obtain ⟨i, j, hiQ, hjQ, hij⟩ :=
      exists_edge_leaving hsc hQ hproper
    change ratio i = m at hiQ
    change ratio j ≠ m at hjQ
    have hjlt : ratio j < m :=
      lt_of_le_of_ne (hratio_le j) hjQ
    have hsum :
        (∑ t, M i t * y t * (m - ratio t)) = 0 := by
      calc
        (∑ t, M i t * y t * (m - ratio t)) =
            ∑ t, (m * (M i t * y t) - M i t * x t) := by
              apply Finset.sum_congr rfl
              intro t _
              rw [← hrecover t]
              ring
        _ = m * (∑ t, M i t * y t) - ∑ t, M i t * x t := by
              rw [Finset.mul_sum, Finset.sum_sub_distrib]
        _ = m * (d i * y i) - d i * x i := by
              rw [hyEig i, hxEig i]
        _ = 0 := by
              rw [← hrecover i, hiQ]
              ring
    have hterm_nonneg :
        ∀ t ∈ Finset.univ, 0 ≤ M i t * y t * (m - ratio t) := by
      intro t _
      exact mul_nonneg
        (mul_nonneg (hM i t) (le_of_lt (hy t)))
        (sub_nonneg.mpr (hratio_le t))
    have hjzero : M i j * y j * (m - ratio j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum
        j (Finset.mem_univ j)
    have hjpos : 0 < M i j * y j * (m - ratio j) :=
      mul_pos (mul_pos hij (hy j)) (sub_pos.mpr hjlt)
    exact hjpos.ne' hjzero
  refine ⟨m, ?_⟩
  intro i
  calc
    x i = y i * ratio i := (hrecover i).symm
    _ = y i * m := by rw [hratio_eq i]
    _ = m * y i := by ring
theorem eigenvector_eq_of_leader_normalized
    (M : ι → ι → ℚ) (d y x : ι → ℚ) (leader : ι)
    (hM : ∀ i j, 0 ≤ M i j)
    (hsc : StronglyConnected (fun i j ↦ 0 < M i j))
    (hy : ∀ i, 0 < y i)
    (hyEig : ∀ i, ∑ j, M i j * y j = d i * y i)
    (hxEig : ∀ i, ∑ j, M i j * x j = d i * x i)
    (hyLeader : y leader = 1) (hxLeader : x leader = 1) :
    x = y := by
  obtain ⟨c, hc⟩ :=
    eigenvector_proportional_of_stronglyConnected M d y x hM hsc hy hyEig hxEig
  have hc_one : c = 1 := by
    have hleader := hc leader
    rw [hyLeader, hxLeader, mul_one] at hleader
    exact hleader.symm
  funext i
  rw [hc i, hc_one, one_mul]
theorem rational_eigenvector_eq_natCast_of_leader_normalized
    (M : ι → ι → ℕ) (d y : ι → ℕ) (x : ι → ℚ) (leader : ι)
    (hsc : StronglyConnected (fun i j ↦ 0 < M i j))
    (hy : ∀ i, 0 < y i)
    (hyEig : ∀ i, ∑ j, M i j * y j = d i * y i)
    (hxEig : ∀ i,
      ∑ j, (M i j : ℚ) * x j = (d i : ℚ) * x i)
    (hyLeader : y leader = 1) (hxLeader : x leader = 1) :
    x = fun i ↦ (y i : ℚ) := by
  have hsc_rat :
      StronglyConnected (fun i j ↦ 0 < (M i j : ℚ)) := by
    simpa only [Nat.cast_pos] using hsc
  have hy_rat : ∀ i, 0 < (y i : ℚ) := by
    intro i
    exact_mod_cast hy i
  have hyEig_rat : ∀ i,
      ∑ j, (M i j : ℚ) * (y j : ℚ) =
        (d i : ℚ) * (y i : ℚ) := by
    intro i
    exact_mod_cast hyEig i
  have hyLeader_rat : (y leader : ℚ) = 1 := by
    exact_mod_cast hyLeader
  exact eigenvector_eq_of_leader_normalized
    (fun i j ↦ (M i j : ℚ)) (fun i ↦ (d i : ℚ))
    (fun i ↦ (y i : ℚ)) x leader
    (fun _ _ ↦ by positivity)
    hsc_rat hy_rat hyEig_rat hxEig hyLeader_rat hxLeader
private theorem sumN_eq_sum_range (q : ℕ) (f : ℕ → ℕ) :
    sumN q f = ∑ i ∈ Finset.range q, f i := by
  induction q with
  | zero => simp
  | succ q ih => simp [ih, Finset.sum_range_succ]
theorem rational_solution_eq_natCast_of_balancedRowSystem
    {q : ℕ} (M : ℕ → ℕ → ℕ) (d y : ℕ → ℕ)
    (x : Fin q → ℚ) (leader : Fin q)
    (hy : ∀ i, i < q → 0 < y i)
    (hBalance : BalancedRowSystem q M d y)
    (hsc : StronglyConnected
      (fun i j : Fin q ↦ 0 < M i.1 j.1))
    (hxEig : ∀ i : Fin q,
      ∑ j : Fin q, (M i.1 j.1 : ℚ) * x j =
        (d i.1 : ℚ) * x i)
    (hyLeader : y leader.1 = 1) (hxLeader : x leader = 1) :
    x = fun i ↦ (y i.1 : ℚ) := by
  letI : Nonempty (Fin q) := ⟨leader⟩
  have hyFin : ∀ i : Fin q, 0 < y i.1 := by
    intro i
    exact hy i.1 i.2
  have hyEigFin : ∀ i : Fin q,
      ∑ j : Fin q, M i.1 j.1 * y j.1 = d i.1 * y i.1 := by
    intro i
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ M i.1 j * y j)]
    simpa only [rowSum, sumN_eq_sum_range] using hBalance i.1 i.2
  exact rational_eigenvector_eq_natCast_of_leader_normalized
    (fun i j : Fin q ↦ M i.1 j.1) (fun i : Fin q ↦ d i.1)
    (fun i : Fin q ↦ y i.1) x leader hsc hyFin hyEigFin hxEig
    hyLeader hxLeader
end RationalMatrix
end DirectedCounting
end
section
namespace DirectedCounting
namespace ExactAnchorSolver
open scoped BigOperators Matrix
variable {q candidate : Nat}
def residualMatrix (A : IntegralAnchorInstance q) :
    Matrix (Fin q) (Fin q) ℚ :=
  fun i j ↦ (A.multiplicity i j : ℚ) -
    if i = j then (A.degree i : ℚ) else 0
def leaderProjector (A : IntegralAnchorInstance q) :
    Matrix (Fin q) (Fin q) ℚ :=
  fun i j ↦ if i = A.leader then
    if j = A.leader then 1 else 0
  else 0
def normalMatrix (A : IntegralAnchorInstance q) :
    Matrix (Fin q) (Fin q) ℚ :=
  (residualMatrix A)ᵀ * residualMatrix A + leaderProjector A
def normalizedRhs (A : IntegralAnchorInstance q) : Fin q → ℚ :=
  fun i ↦ if i = A.leader then 1 else 0
theorem residualMatrix_mulVec_apply
    (A : IntegralAnchorInstance q) (x : Fin q → ℚ) (i : Fin q) :
    (residualMatrix A *ᵥ x) i =
      (∑ j, (A.multiplicity i j : ℚ) * x j) -
        (A.degree i : ℚ) * x i := by
  classical
  simp only [residualMatrix, Matrix.mulVec, dotProduct]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp
theorem leaderProjector_mulVec
    (A : IntegralAnchorInstance q) (x : Fin q → ℚ) :
    leaderProjector A *ᵥ x =
      fun i ↦ if i = A.leader then x A.leader else 0 := by
  classical
  funext i
  by_cases hi : i = A.leader
  · subst i
    simp [leaderProjector, Matrix.mulVec, dotProduct]
  · simp [leaderProjector, Matrix.mulVec, dotProduct, hi]
theorem dotProduct_normalMatrix_mulVec
    (A : IntegralAnchorInstance q) (x : Fin q → ℚ) :
    x ⬝ᵥ (normalMatrix A *ᵥ x) =
      (residualMatrix A *ᵥ x) ⬝ᵥ (residualMatrix A *ᵥ x) +
        x A.leader * x A.leader := by
  classical
  rw [normalMatrix, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    leaderProjector_mulVec]
  simp [dotProduct]
theorem residualMatrix_mulVec_natCast_eq_zero
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    residualMatrix A *ᵥ (fun i ↦ (output.weight i : ℚ)) = 0 := by
  funext i
  rw [residualMatrix_mulVec_apply]
  have hbalance :
      (∑ j, (A.multiplicity i j : ℚ) * (output.weight j : ℚ)) =
        (A.degree i : ℚ) * (output.weight i : ℚ) := by
    exact_mod_cast valid.balance i
  rw [hbalance, sub_self]
  rfl
theorem normalMatrix_mulVec_natCast_eq_rhs
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    normalMatrix A *ᵥ (fun i ↦ (output.weight i : ℚ)) =
      normalizedRhs A := by
  rw [normalMatrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    residualMatrix_mulVec_natCast_eq_zero A output valid,
    Matrix.mulVec_zero, zero_add, leaderProjector_mulVec]
  funext i
  simp [normalizedRhs, valid.leader_weight]
theorem rational_support_stronglyConnected
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    StronglyConnected
      (fun i j : Fin q ↦ 0 < (A.multiplicity i j : ℚ)) := by
  have hbool := strongConnectivityCheck_sound
    (IntegralAnchorInstance.support A)
    valid.support_strongly_connected
  simpa [IntegralAnchorInstance.support, Nat.cast_pos] using hbool
theorem eq_zero_of_residual_eq_zero_of_leader_eq_zero
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output)
    (x : Fin q → ℚ)
    (hresidual : residualMatrix A *ᵥ x = 0)
    (hleader : x A.leader = 0) :
    x = 0 := by
  letI : Nonempty (Fin q) := ⟨A.leader⟩
  have hyPos : ∀ i : Fin q, 0 < (output.weight i : ℚ) := by
    intro i
    exact_mod_cast valid.weight_pos i
  have hyEig : ∀ i : Fin q,
      (∑ j, (A.multiplicity i j : ℚ) * (output.weight j : ℚ)) =
        (A.degree i : ℚ) * (output.weight i : ℚ) := by
    intro i
    exact_mod_cast valid.balance i
  have hxEig : ∀ i : Fin q,
      (∑ j, (A.multiplicity i j : ℚ) * x j) =
        (A.degree i : ℚ) * x i := by
    intro i
    have hi := congrFun hresidual i
    rw [residualMatrix_mulVec_apply] at hi
    simpa only [Pi.zero_apply, sub_eq_zero] using hi
  obtain ⟨c, hc⟩ := eigenvector_proportional_of_stronglyConnected
    (fun i j : Fin q ↦ (A.multiplicity i j : ℚ))
    (fun i : Fin q ↦ (A.degree i : ℚ))
    (fun i : Fin q ↦ (output.weight i : ℚ)) x
    (fun _i _j ↦ by positivity)
    (rational_support_stronglyConnected A output valid)
    hyPos hyEig hxEig
  have hcZero : c = 0 := by
    have h := hc A.leader
    simpa [hleader, valid.leader_weight] using h.symm
  funext i
  simp [hc i, hcZero]
theorem eq_zero_of_normalMatrix_mulVec_eq_zero
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output)
    (x : Fin q → ℚ)
    (hnormal : normalMatrix A *ᵥ x = 0) :
    x = 0 := by
  have henergy := dotProduct_normalMatrix_mulVec A x
  rw [hnormal, dotProduct_zero] at henergy
  let z := residualMatrix A *ᵥ x
  have hzNonneg : 0 ≤ z ⬝ᵥ z := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _hi ↦ mul_self_nonneg (z i)
  have hleaderNonneg : 0 ≤ x A.leader * x A.leader :=
    mul_self_nonneg _
  have hzZero : z ⬝ᵥ z = 0 := by
    dsimp only [z]
    nlinarith
  have hleaderSqZero : x A.leader * x A.leader = 0 := by
    dsimp only [z] at hzNonneg
    nlinarith
  have hresidual : residualMatrix A *ᵥ x = 0 := by
    exact dotProduct_self_eq_zero.mp hzZero
  have hleader : x A.leader = 0 := by
    exact mul_self_eq_zero.mp hleaderSqZero
  exact eq_zero_of_residual_eq_zero_of_leader_eq_zero
    A output valid x hresidual hleader
theorem normalMatrix_mulVec_injective
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    Function.Injective (normalMatrix A).mulVec := by
  intro x y hxy
  have hzero : normalMatrix A *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hsub := eq_zero_of_normalMatrix_mulVec_eq_zero
    A output valid (x - y) hzero
  exact sub_eq_zero.mp hsub
theorem normalMatrix_det_ne_zero
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    (normalMatrix A).det ≠ 0 := by
  have hunit : IsUnit (normalMatrix A) :=
    Matrix.mulVec_injective_iff_isUnit.mp
      (normalMatrix_mulVec_injective A output valid)
  exact ((Matrix.isUnit_iff_isUnit_det (normalMatrix A)).mp hunit).ne_zero
def rationalSolution (A : IntegralAnchorInstance q) : Fin q → ℚ :=
  (normalMatrix A).det⁻¹ •
    Matrix.cramer (normalMatrix A) (normalizedRhs A)
theorem normalMatrix_mulVec_rationalSolution_eq_rhs
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    normalMatrix A *ᵥ rationalSolution A = normalizedRhs A := by
  have hdet := normalMatrix_det_ne_zero A output valid
  unfold rationalSolution
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer]
  simp [hdet]
theorem rationalSolution_eq_natCast
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    rationalSolution A = fun i ↦ (output.weight i : ℚ) := by
  apply normalMatrix_mulVec_injective A output valid
  rw [normalMatrix_mulVec_rationalSolution_eq_rhs A output valid,
    normalMatrix_mulVec_natCast_eq_rhs A output valid]
theorem rationalSolution_leader
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    rationalSolution A A.leader = 1 := by
  rw [rationalSolution_eq_natCast A output valid]
  change (output.weight A.leader : ℚ) = 1
  exact_mod_cast valid.leader_weight
theorem rationalSolution_balance
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) (i : Fin q) :
    (∑ j, (A.multiplicity i j : ℚ) * rationalSolution A j) =
      (A.degree i : ℚ) * rationalSolution A i := by
  rw [rationalSolution_eq_natCast A output valid]
  change (∑ j, (A.multiplicity i j : ℚ) * (output.weight j : ℚ)) =
    (A.degree i : ℚ) * (output.weight i : ℚ)
  exact_mod_cast valid.balance i
theorem rationalSolution_pos
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) (i : Fin q) :
    0 < rationalSolution A i := by
  rw [rationalSolution_eq_natCast A output valid]
  change (0 : ℚ) < (output.weight i : ℚ)
  exact_mod_cast valid.weight_pos i
def rationalVectorToNat? (x : Fin q → ℚ) : Option (Fin q → Nat) :=
  if ∀ i, (x i).den = 1 ∧ 0 ≤ (x i).num then
    some (fun i ↦ (x i).num.toNat)
  else none
theorem rationalVectorToNat?_natCast (y : Fin q → Nat) :
    rationalVectorToNat? (fun i ↦ (y i : ℚ)) = some y := by
  simp [rationalVectorToNat?]
def solveNat? (A : IntegralAnchorInstance q) : Option (Fin q → Nat) :=
  rationalVectorToNat? (rationalSolution A)
theorem solveNat?_eq_some
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    solveNat? A = some output.weight := by
  unfold solveNat?
  rw [rationalSolution_eq_natCast A output valid]
  exact rationalVectorToNat?_natCast output.weight
def solveOutput? (candidate : Nat) (A : IntegralAnchorInstance q) :
    Option (IntegralAnchorInstance.Output q candidate) :=
  (solveNat? A).map fun weight ↦ ⟨weight⟩
theorem solveOutput?_eq_some
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    solveOutput? candidate A = some output := by
  unfold solveOutput?
  rw [solveNat?_eq_some A output valid]
  rfl
end ExactAnchorSolver
end DirectedCounting
end
section
namespace DirectedCounting
namespace VerifiedGaussianAnchorSolver
open scoped BigOperators Matrix
variable {q : Nat}
structure RationalSystem (q : Nat) where
  coeff : Matrix (Fin q) (Fin q) ℚ
  rhs : Fin q → ℚ
namespace RationalSystem
inductive RowOp (q : Nat) where
  | swap (i j : Fin q)
  | scale (i : Fin q) (c : ℚ)
  | add (target source : Fin q) (c : ℚ)
deriving DecidableEq, Repr
namespace RowOp
def Valid : RowOp q → Prop
  | .swap _ _ => True
  | .scale _ c => c ≠ 0
  | .add target source _ => target ≠ source
instance (op : RowOp q) : Decidable op.Valid := by
  cases op <;> simp [Valid] <;> infer_instance
def transform (op : RowOp q) (v : Fin q → ℚ) : Fin q → ℚ :=
  match op with
  | .swap i j => fun r ↦
      if r = i then v j else if r = j then v i else v r
  | .scale i c => fun r ↦ if r = i then c * v i else v r
  | .add target source c => fun r ↦
      if r = target then v target + c * v source else v r
def inverse : RowOp q → RowOp q
  | .swap i j => .swap i j
  | .scale i c => .scale i c⁻¹
  | .add target source c => .add target source (-c)
theorem inverse_transform (op : RowOp q) (valid : op.Valid)
    (v : Fin q → ℚ) :
    op.inverse.transform (op.transform v) = v := by
  funext r
  cases op with
  | swap i j =>
      by_cases hij : i = j
      · subst j
        by_cases hri : r = i
        · subst r
          simp [inverse, transform]
        · simp [inverse, transform, hri]
      · have hji : j ≠ i := Ne.symm hij
        by_cases hri : r = i
        · subst r
          simp [inverse, transform, hji]
        · by_cases hrj : r = j
          · subst r
            simp [inverse, transform, hji]
          · simp [inverse, transform, hri, hrj]
  | scale i c =>
      by_cases hri : r = i
      · subst r
        simp only [Valid] at valid
        simp [inverse, transform, valid]
      · simp [inverse, transform, hri]
  | add target source c =>
      simp only [Valid] at valid
      by_cases hrt : r = target
      · subst r
        have hst : source ≠ target := Ne.symm valid
        simp [inverse, transform, hst]
      · simp [inverse, transform, hrt]
theorem transform_injective (op : RowOp q) (valid : op.Valid) :
    Function.Injective op.transform := by
  intro v w hvw
  rw [← op.inverse_transform valid v, ← op.inverse_transform valid w, hvw]
end RowOp
variable (S : RationalSystem q)
def applyRowOp (op : RowOp q) : RationalSystem q where
  coeff := fun r c ↦ op.transform (fun i ↦ S.coeff i c) r
  rhs := op.transform S.rhs
theorem applyRowOp_mulVec (op : RowOp q) (x : Fin q → ℚ) :
    (S.applyRowOp op).coeff *ᵥ x = op.transform (S.coeff *ᵥ x) := by
  funext r
  cases op with
  | swap i j =>
      by_cases hri : r = i <;> by_cases hrj : r = j <;>
        simp [applyRowOp, RowOp.transform, Matrix.mulVec, dotProduct, hri, hrj]
  | scale i c =>
      by_cases hri : r = i
      · subst r
        simp only [applyRowOp, RowOp.transform, if_pos, Matrix.mulVec,
          dotProduct]
        simp_rw [mul_assoc]
        rw [Finset.mul_sum]
      · simp [applyRowOp, RowOp.transform, Matrix.mulVec, dotProduct, hri]
  | add target source c =>
      by_cases hrt : r = target
      · subst r
        simp only [applyRowOp, RowOp.transform, if_pos, Matrix.mulVec,
          dotProduct]
        simp_rw [add_mul, mul_assoc]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      · simp [applyRowOp, RowOp.transform, Matrix.mulVec, dotProduct, hrt]
def Satisfies (x : Fin q → ℚ) : Prop := S.coeff *ᵥ x = S.rhs
theorem applyRowOp_satisfies_iff (op : RowOp q) (valid : op.Valid)
    (x : Fin q → ℚ) :
    (S.applyRowOp op).Satisfies x ↔ S.Satisfies x := by
  unfold Satisfies
  rw [S.applyRowOp_mulVec]
  change op.transform (S.coeff *ᵥ x) = op.transform S.rhs ↔ _
  exact (op.transform_injective valid).eq_iff
def replay : RationalSystem q → List (RowOp q) → RationalSystem q
  | state, [] => state
  | state, op :: ops => replay (state.applyRowOp op) ops
def TranscriptValid (ops : List (RowOp q)) : Prop :=
  ops.Forall RowOp.Valid
instance (ops : List (RowOp q)) : Decidable (TranscriptValid ops) := by
  unfold TranscriptValid
  infer_instance
theorem replay_satisfies_iff (ops : List (RowOp q))
    (valid : TranscriptValid ops) (x : Fin q → ℚ) :
    (replay S ops).Satisfies x ↔ S.Satisfies x := by
  induction ops generalizing S with
  | nil => simp [replay]
  | cons op ops ih =>
      simp only [TranscriptValid, List.forall_cons] at valid
      rw [replay, ih (S := S.applyRowOp op) valid.2,
        S.applyRowOp_satisfies_iff op valid.1]
def verifyTranscript (ops : List (RowOp q)) : Option (Fin q → ℚ) :=
  let final := replay S ops
  if TranscriptValid ops ∧ final.coeff = 1 then some final.rhs else none
theorem verifyTranscript_sound (ops : List (RowOp q)) (x : Fin q → ℚ)
    (accepted : S.verifyTranscript ops = some x) :
    S.Satisfies x := by
  let final := replay S ops
  change (if TranscriptValid ops ∧ final.coeff = 1 then
    some final.rhs else none) = some x at accepted
  by_cases hcheck : TranscriptValid ops ∧ final.coeff = 1
  · rw [if_pos hcheck] at accepted
    have hx : (replay S ops).rhs = x := by
      simpa only [final, Option.some.injEq] using accepted
    have hcoeff : (replay S ops).coeff = 1 := by
      simpa only [final] using hcheck.2
    have hfinal : (replay S ops).Satisfies x := by
      unfold Satisfies
      rw [hcoeff, Matrix.one_mulVec, hx]
    exact ((S.replay_satisfies_iff ops hcheck.1 x).mp hfinal)
  · rw [if_neg hcheck] at accepted
    simp at accepted
structure GaussianState (q : Nat) where
  system : RationalSystem q
  opsRev : List (RowOp q)
  ok : Bool
namespace GaussianState
def emit (state : GaussianState q) (op : RowOp q) : GaussianState q where
  system := state.system.applyRowOp op
  opsRev := op :: state.opsRev
  ok := state.ok
def fail (state : GaussianState q) : GaussianState q :=
  { state with ok := false }
theorem emit_opsRev_length (state : GaussianState q) (op : RowOp q) :
    (state.emit op).opsRev.length = state.opsRev.length + 1 := by
  simp [emit]
end GaussianState
def findPivot? (system : RationalSystem q) (pivot : Fin q) : Option (Fin q) :=
  (List.finRange q).find? fun row ↦
    decide (pivot.1 ≤ row.1 ∧ system.coeff row pivot ≠ 0)
def eliminateOne (pivot : Fin q) (state : GaussianState q)
    (row : Fin q) : GaussianState q :=
  if state.ok then
    if row = pivot then state
    else state.emit (.add row pivot (-state.system.coeff row pivot))
  else state
def eliminateRows (pivot : Fin q) (rows : List (Fin q))
    (state : GaussianState q) : GaussianState q :=
  rows.foldl (eliminateOne pivot) state
def pivotStep (state : GaussianState q) (pivot : Fin q) : GaussianState q :=
  if state.ok then
    match findPivot? state.system pivot with
    | none => state.fail
    | some row =>
        let swapped := state.emit (.swap pivot row)
        let pivotValue := swapped.system.coeff pivot pivot
        if pivotValue = 0 then swapped.fail
        else
          let normalized := swapped.emit (.scale pivot pivotValue⁻¹)
          eliminateRows pivot (List.finRange q) normalized
  else state
def runGaussian (system : RationalSystem q) : GaussianState q :=
  (List.finRange q).foldl pivotStep
    { system := system, opsRev := [], ok := true }
structure GaussianOutput (q : Nat) where
  transcript : List (RowOp q)
  candidate : Fin q → ℚ
  generatorSucceeded : Bool
def generate (system : RationalSystem q) : GaussianOutput q :=
  let final := runGaussian system
  { transcript := final.opsRev.reverse
    candidate := final.system.rhs
    generatorSucceeded := final.ok }
def solve? (system : RationalSystem q) : Option (Fin q → ℚ) :=
  let output := generate system
  if output.generatorSucceeded then
    system.verifyTranscript output.transcript
  else none
theorem solve?_sound (system : RationalSystem q) (x : Fin q → ℚ)
    (accepted : solve? system = some x) :
    system.Satisfies x := by
  let output := generate system
  change (if output.generatorSucceeded = true then
    system.verifyTranscript output.transcript else none) = some x at accepted
  by_cases hsuccess : output.generatorSucceeded = true
  · rw [if_pos hsuccess] at accepted
    exact system.verifyTranscript_sound output.transcript x accepted
  · rw [if_neg hsuccess] at accepted
    simp at accepted
theorem eliminateOne_opsRev_length_le
    (pivot row : Fin q) (state : GaussianState q) :
    (eliminateOne pivot state row).opsRev.length ≤
      state.opsRev.length + 1 := by
  by_cases hok : state.ok = true
  · by_cases hrow : row = pivot
    · simp [eliminateOne, hok, hrow]
    · simp [eliminateOne, hok, hrow, GaussianState.emit]
  · simp [eliminateOne, hok]
theorem eliminateRows_opsRev_length_le
    (pivot : Fin q) (rows : List (Fin q)) (state : GaussianState q) :
    (eliminateRows pivot rows state).opsRev.length ≤
      state.opsRev.length + rows.length := by
  induction rows generalizing state with
  | nil => simp [eliminateRows]
  | cons row rows ih =>
      have hstep := eliminateOne_opsRev_length_le pivot row state
      have htail := ih (state := eliminateOne pivot state row)
      change (eliminateRows pivot rows (eliminateOne pivot state row)).opsRev.length ≤
        state.opsRev.length + (row :: rows).length
      calc
        _ ≤ (eliminateOne pivot state row).opsRev.length + rows.length :=
          htail
        _ ≤ (state.opsRev.length + 1) + rows.length :=
          Nat.add_le_add_right hstep _
        _ = state.opsRev.length + (row :: rows).length := by simp; omega
theorem pivotStep_opsRev_length_le
    (state : GaussianState q) (pivot : Fin q) :
    (pivotStep state pivot).opsRev.length ≤
      state.opsRev.length + (q + 2) := by
  by_cases hok : state.ok = true
  · cases hpivot : findPivot? state.system pivot with
    | none =>
        simp [pivotStep, hok, hpivot, GaussianState.fail]
    | some row =>
        let swapped := state.emit (.swap pivot row)
        by_cases hvalue : swapped.system.coeff pivot pivot = 0
        · simp only [pivotStep, hok, if_true, hpivot, swapped, hvalue]
          simp [GaussianState.fail, GaussianState.emit]
        · let normalized := swapped.emit
              (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
          have heliminate := eliminateRows_opsRev_length_le pivot
            (List.finRange q) normalized
          have hnormalized : normalized.opsRev.length =
              state.opsRev.length + 2 := by
            simp [normalized, swapped, GaussianState.emit]
          simp only [pivotStep, hok, if_true, hpivot, swapped, hvalue,
            if_false]
          change (eliminateRows pivot (List.finRange q) normalized).opsRev.length ≤
            state.opsRev.length + (q + 2)
          simp only [List.length_finRange] at heliminate
          omega
  · simp [pivotStep, hok]
theorem foldl_pivotStep_opsRev_length_le
    (pivots : List (Fin q)) (state : GaussianState q) :
    (pivots.foldl pivotStep state).opsRev.length ≤
      state.opsRev.length + pivots.length * (q + 2) := by
  induction pivots generalizing state with
  | nil => simp
  | cons pivot pivots ih =>
      have hstep := pivotStep_opsRev_length_le state pivot
      have htail := ih (state := pivotStep state pivot)
      simp only [List.foldl_cons, List.length_cons]
      calc
        ((pivot :: pivots).foldl pivotStep state).opsRev.length =
            (pivots.foldl pivotStep (pivotStep state pivot)).opsRev.length := rfl
        _ ≤ (pivotStep state pivot).opsRev.length +
            pivots.length * (q + 2) := htail
        _ ≤ (state.opsRev.length + (q + 2)) +
            pivots.length * (q + 2) :=
          Nat.add_le_add_right hstep _
        _ = state.opsRev.length + (pivots.length + 1) * (q + 2) := by
          simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
theorem runGaussian_opsRev_length_le (system : RationalSystem q) :
    (runGaussian system).opsRev.length ≤ q * (q + 2) := by
  have h := foldl_pivotStep_opsRev_length_le (List.finRange q)
    ({ system := system, opsRev := [], ok := true } : GaussianState q)
  simpa [runGaussian] using h
theorem generate_transcript_length_le (system : RationalSystem q) :
    (generate system).transcript.length ≤ q * (q + 2) := by
  simpa [generate] using runGaussian_opsRev_length_le system
namespace RowOp
def fieldOperationCost : RowOp q → Nat
  | .swap _ _ => 0
  | .scale _ _ => q + 2
  | .add _ _ _ => 2 * (q + 1) + 1
theorem fieldOperationCost_le (op : RowOp q) :
    op.fieldOperationCost ≤ 3 * (q + 1) := by
  cases op with
  | swap => simp [fieldOperationCost]
  | scale => simp [fieldOperationCost]; omega
  | add => simp [fieldOperationCost]
end RowOp
def transcriptFieldOperationCost (ops : List (RowOp q)) : Nat :=
  (ops.map RowOp.fieldOperationCost).sum
theorem transcriptFieldOperationCost_reverse (ops : List (RowOp q)) :
    transcriptFieldOperationCost ops.reverse =
      transcriptFieldOperationCost ops := by
  simp [transcriptFieldOperationCost]
theorem transcriptFieldOperationCost_le (ops : List (RowOp q)) :
    transcriptFieldOperationCost ops ≤
      ops.length * (3 * (q + 1)) := by
  induction ops with
  | nil => simp [transcriptFieldOperationCost]
  | cons op ops ih =>
      unfold transcriptFieldOperationCost at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hop := RowOp.fieldOperationCost_le op
      calc
        op.fieldOperationCost + (ops.map RowOp.fieldOperationCost).sum ≤
            3 * (q + 1) + ops.length * (3 * (q + 1)) :=
          Nat.add_le_add hop ih
        _ = (ops.length + 1) * (3 * (q + 1)) := by
          simp [Nat.add_mul, Nat.add_comm]
def gaussianFieldOperationBound (q : Nat) : Nat :=
  q * (q + 2) * (3 * (q + 1))
theorem generate_fieldOperationCost_le (system : RationalSystem q) :
    transcriptFieldOperationCost (generate system).transcript ≤
      gaussianFieldOperationBound q := by
  calc
    transcriptFieldOperationCost (generate system).transcript ≤
        (generate system).transcript.length * (3 * (q + 1)) :=
      transcriptFieldOperationCost_le _
    _ ≤ (q * (q + 2)) * (3 * (q + 1)) :=
      Nat.mul_le_mul_right _ (generate_transcript_length_le system)
    _ = gaussianFieldOperationBound q := rfl
theorem gaussianFieldOperationBound_le_cubic (q : Nat) :
    gaussianFieldOperationBound q ≤ 3 * (q + 2) ^ 3 := by
  unfold gaussianFieldOperationBound
  have hq : q ≤ q + 2 := by omega
  have hqOne : q + 1 ≤ q + 2 := by omega
  calc
    q * (q + 2) * (3 * (q + 1)) ≤
        (q + 2) * (q + 2) * (3 * (q + 2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hq (Nat.le_refl _))
        (Nat.mul_le_mul_left 3 hqOne)
    _ = 3 * (q + 2) ^ 3 := by ring
end RationalSystem
def anchorSystem (A : IntegralAnchorInstance q) : RationalSystem q where
  coeff := ExactAnchorSolver.normalMatrix A
  rhs := ExactAnchorSolver.normalizedRhs A
def solveAnchor? (A : IntegralAnchorInstance q) : Option (Fin q → ℚ) :=
  RationalSystem.solve? (anchorSystem A)
theorem solveAnchor?_sound (A : IntegralAnchorInstance q) (x : Fin q → ℚ)
    (accepted : solveAnchor? A = some x) :
    ExactAnchorSolver.normalMatrix A *ᵥ x =
      ExactAnchorSolver.normalizedRhs A := by
  exact RationalSystem.solve?_sound (anchorSystem A) x accepted
theorem solveAnchor?_eq_natCast_of_some
    {candidate : Nat}
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) (x : Fin q → ℚ)
    (accepted : solveAnchor? A = some x) :
    x = fun i ↦ (output.weight i : ℚ) := by
  apply ExactAnchorSolver.normalMatrix_mulVec_injective A output valid
  rw [solveAnchor?_sound A x accepted,
    ExactAnchorSolver.normalMatrix_mulVec_natCast_eq_rhs A output valid]
def solveAnchorNat? (A : IntegralAnchorInstance q) :
    Option (Fin q → Nat) :=
  (solveAnchor? A).bind ExactAnchorSolver.rationalVectorToNat?
theorem solveAnchorNat?_eq_of_some
    {candidate : Nat}
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) (weight : Fin q → Nat)
    (accepted : solveAnchorNat? A = some weight) :
    weight = output.weight := by
  cases hsolve : solveAnchor? A with
  | none =>
      simp [solveAnchorNat?, hsolve] at accepted
  | some x =>
      have hx := solveAnchor?_eq_natCast_of_some A output valid x hsolve
      unfold solveAnchorNat? at accepted
      rw [hsolve, hx] at accepted
      simp only [Option.bind_some] at accepted
      rw [ExactAnchorSolver.rationalVectorToNat?_natCast] at accepted
      exact (Option.some.inj accepted).symm
def GeneratorCompleteFor (system : RationalSystem q) : Prop :=
  ∃ x, RationalSystem.solve? system = some x
end VerifiedGaussianAnchorSolver
end DirectedCounting
end
section
namespace DirectedCounting
namespace GaussianGeneratorCompleteness
open scoped BigOperators Matrix
open VerifiedGaussianAnchorSolver
open VerifiedGaussianAnchorSolver.RationalSystem
variable {q : Nat}
def ProcessedColumns (A : Matrix (Fin q) (Fin q) ℚ) (k : Nat) : Prop :=
  ∀ j : Fin q, j.1 < k → ∀ r : Fin q,
    A r j = if r = j then 1 else 0
theorem processedColumns_zero_below
    {A : Matrix (Fin q) (Fin q) ℚ} {k : Nat}
    (processed : ProcessedColumns A k)
    {j r : Fin q} (hj : j.1 < k) (hr : k ≤ r.1) :
    A r j = 0 := by
  rw [processed j hj r]
  have hrj : r ≠ j := by
    intro h
    subst r
    omega
  simp [hrj]
def dependencyVector (A : Matrix (Fin q) (Fin q) ℚ) (pivot : Fin q) :
    Fin q → ℚ :=
  fun j ↦ if j = pivot then 1
    else if j.1 < pivot.1 then -A j pivot else 0
theorem dependencyVector_pivot
    (A : Matrix (Fin q) (Fin q) ℚ) (pivot : Fin q) :
    dependencyVector A pivot pivot = 1 := by
  simp [dependencyVector]
theorem dependencyVector_ne_zero
    (A : Matrix (Fin q) (Fin q) ℚ) (pivot : Fin q) :
    dependencyVector A pivot ≠ 0 := by
  intro hzero
  have hpivot := congrFun hzero pivot
  simp [dependencyVector] at hpivot
theorem mulVec_dependencyVector_eq_zero
    (A : Matrix (Fin q) (Fin q) ℚ) (pivot : Fin q)
    (processed : ProcessedColumns A pivot.1)
    (noPivot : ∀ r : Fin q, pivot.1 ≤ r.1 → A r pivot = 0) :
    A *ᵥ dependencyVector A pivot = 0 := by
  funext r
  unfold Matrix.mulVec dotProduct
  by_cases hr : r.1 < pivot.1
  · have hrp : r ≠ pivot := by
      intro h
      subst r
      omega
    let term : Fin q → ℚ := fun j ↦ A r j * dependencyVector A pivot j
    have hpivotMem : pivot ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
    have hrMem : r ∈ (Finset.univ.erase pivot : Finset (Fin q)) := by
      simp [hrp]
    have htermPivot : term pivot = A r pivot := by
      simp [term, dependencyVector]
    have htermR : term r = -A r pivot := by
      unfold term dependencyVector
      rw [if_neg hrp, if_pos hr, processed r hr r]
      simp
    have hrest :
        (∑ j ∈ (Finset.univ.erase pivot).erase r, term j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
      have hjPivot : j ≠ pivot :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      change A r j * dependencyVector A pivot j = 0
      by_cases hjlt : j.1 < pivot.1
      · rw [processed j hjlt r]
        simp [dependencyVector, hjPivot, hjlt, Ne.symm hjr]
      · simp [dependencyVector, hjPivot, hjlt]
    calc
      (∑ j, A r j * dependencyVector A pivot j) =
          term pivot + ∑ j ∈ (Finset.univ.erase pivot), term j := by
        exact (Finset.add_sum_erase Finset.univ term hpivotMem).symm
      _ = term pivot +
          (term r + ∑ j ∈ (Finset.univ.erase pivot).erase r, term j) := by
        rw [Finset.add_sum_erase (Finset.univ.erase pivot) term hrMem]
      _ = A r pivot + (-A r pivot) + 0 := by
        rw [htermPivot, htermR, hrest]
        ring
      _ = 0 := by ring
  · have hrge : pivot.1 ≤ r.1 := by omega
    apply Finset.sum_eq_zero
    intro j _hj
    by_cases hjPivot : j = pivot
    · subst j
      simp [dependencyVector, noPivot r hrge]
    · by_cases hjlt : j.1 < pivot.1
      · have hrj : r ≠ j := by
          intro h
          subst r
          omega
        change A r j * dependencyVector A pivot j = 0
        rw [processed j hjlt r]
        simp [dependencyVector, hjPivot, hjlt, hrj]
      · simp [dependencyVector, hjPivot, hjlt]
theorem exists_eligible_pivot
    (A : Matrix (Fin q) (Fin q) ℚ) (pivot : Fin q)
    (processed : ProcessedColumns A pivot.1)
    (injective : Function.Injective A.mulVec) :
    ∃ r : Fin q, pivot.1 ≤ r.1 ∧ A r pivot ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hkernel := mulVec_dependencyVector_eq_zero A pivot processed hnone
  have heq : dependencyVector A pivot = 0 := by
    apply injective
    rw [hkernel, Matrix.mulVec_zero]
  exact dependencyVector_ne_zero A pivot heq
theorem findPivot?_some_property
    (system : RationalSystem q) (pivot row : Fin q)
    (found : findPivot? system pivot = some row) :
    pivot.1 ≤ row.1 ∧ system.coeff row pivot ≠ 0 := by
  unfold findPivot? at found
  have hp := List.find?_some found
  simpa using hp
theorem findPivot?_exists_of_injective
    (system : RationalSystem q) (pivot : Fin q)
    (processed : ProcessedColumns system.coeff pivot.1)
    (injective : Function.Injective system.coeff.mulVec) :
    ∃ row, findPivot? system pivot = some row := by
  obtain ⟨row, hrow, hnonzero⟩ :=
    exists_eligible_pivot system.coeff pivot processed injective
  have hpredicate :
      decide (pivot.1 ≤ row.1 ∧ system.coeff row pivot ≠ 0) = true := by
    simp [hrow, hnonzero]
  have hisSome :
      ((List.finRange q).find? fun r ↦
        decide (pivot.1 ≤ r.1 ∧ system.coeff r pivot ≠ 0)).isSome := by
    rw [← Fin.find?_eq_find?_finRange]
    exact Fin.isSome_find?_of_eq_true hpredicate
  cases hfound : findPivot? system pivot with
  | none =>
      unfold findPivot? at hfound
      rw [hfound] at hisSome
      simp at hisSome
  | some found => exact ⟨found, rfl⟩
theorem applyRowOp_coeff_mulVec_injective
    (system : RationalSystem q) (op : RowOp q) (valid : op.Valid)
    (injective : Function.Injective system.coeff.mulVec) :
    Function.Injective (system.applyRowOp op).coeff.mulVec := by
  intro x y hxy
  apply injective
  apply op.transform_injective valid
  simpa only [system.applyRowOp_mulVec op x,
    system.applyRowOp_mulVec op y] using hxy
theorem processedColumns_apply_swap
    (system : RationalSystem q) {k : Nat} (processed : ProcessedColumns system.coeff k)
    (i j : Fin q) (hi : k ≤ i.1) (hj : k ≤ j.1) :
    ProcessedColumns (system.applyRowOp (.swap i j)).coeff k := by
  intro col hcol r
  change (if r = i then system.coeff j col
    else if r = j then system.coeff i col else system.coeff r col) = _
  by_cases hri : r = i
  · subst r
    have hicol : i ≠ col := by
      intro h
      subst i
      omega
    rw [if_pos rfl, processedColumns_zero_below processed hcol hj]
    simp [hicol]
  · by_cases hrj : r = j
    · subst r
      have hjcol : j ≠ col := by
        intro h
        subst j
        omega
      rw [if_neg hri, if_pos rfl,
        processedColumns_zero_below processed hcol hi]
      simp [hjcol]
    · rw [if_neg hri, if_neg hrj, processed col hcol r]
theorem processedColumns_apply_scale
    (system : RationalSystem q) {k : Nat} (processed : ProcessedColumns system.coeff k)
    (i : Fin q) (hi : k ≤ i.1) (c : ℚ) :
    ProcessedColumns (system.applyRowOp (.scale i c)).coeff k := by
  intro col hcol r
  change (if r = i then c * system.coeff i col else system.coeff r col) = _
  by_cases hri : r = i
  · subst r
    have hicol : i ≠ col := by
      intro h
      subst i
      omega
    rw [if_pos rfl, processedColumns_zero_below processed hcol hi]
    simp [hicol]
  · rw [if_neg hri, processed col hcol r]
theorem processedColumns_apply_add
    (system : RationalSystem q) {k : Nat} (processed : ProcessedColumns system.coeff k)
    (target source : Fin q) (hsource : k ≤ source.1) (c : ℚ) :
    ProcessedColumns (system.applyRowOp (.add target source c)).coeff k := by
  intro col hcol r
  change (if r = target then
    system.coeff target col + c * system.coeff source col
    else system.coeff r col) = _
  by_cases hrt : r = target
  · subst r
    rw [if_pos rfl, processedColumns_zero_below processed hcol hsource,
      processed col hcol target]
    simp
  · rw [if_neg hrt, processed col hcol r]
theorem eliminateOne_ok
    (pivot row : Fin q) (state : GaussianState q)
    (ok : state.ok = true) :
    (eliminateOne pivot state row).ok = true := by
  by_cases hrow : row = pivot <;>
    simp [eliminateOne, ok, hrow, GaussianState.emit]
theorem eliminateRows_ok
    (pivot : Fin q) (rows : List (Fin q)) (state : GaussianState q)
    (ok : state.ok = true) :
    (eliminateRows pivot rows state).ok = true := by
  induction rows generalizing state with
  | nil => simpa [eliminateRows]
  | cons row rows ih =>
      change (eliminateRows pivot rows
        (eliminateOne pivot state row)).ok = true
      exact ih (state := eliminateOne pivot state row)
        (eliminateOne_ok pivot row state ok)
theorem eliminateOne_processedColumns
    (pivot row : Fin q) (state : GaussianState q) {k : Nat}
    (hpivot : k ≤ pivot.1)
    (processed : ProcessedColumns state.system.coeff k) :
    ProcessedColumns (eliminateOne pivot state row).system.coeff k := by
  by_cases ok : state.ok = true
  · by_cases hrow : row = pivot
    · simpa [eliminateOne, ok, hrow]
    · simpa [eliminateOne, ok, hrow, GaussianState.emit] using
        processedColumns_apply_add state.system processed row pivot hpivot
          (-state.system.coeff row pivot)
  · simpa [eliminateOne, ok]
theorem eliminateRows_processedColumns
    (pivot : Fin q) (rows : List (Fin q)) (state : GaussianState q) {k : Nat}
    (hpivot : k ≤ pivot.1)
    (processed : ProcessedColumns state.system.coeff k) :
    ProcessedColumns (eliminateRows pivot rows state).system.coeff k := by
  induction rows generalizing state with
  | nil => simpa [eliminateRows]
  | cons row rows ih =>
      change ProcessedColumns
        (eliminateRows pivot rows (eliminateOne pivot state row)).system.coeff k
      exact ih (state := eliminateOne pivot state row)
        (eliminateOne_processedColumns pivot row state hpivot processed)
theorem eliminateOne_coeff_mulVec_injective
    (pivot row : Fin q) (state : GaussianState q)
    (injective : Function.Injective state.system.coeff.mulVec) :
    Function.Injective (eliminateOne pivot state row).system.coeff.mulVec := by
  by_cases ok : state.ok = true
  · by_cases hrow : row = pivot
    · simpa [eliminateOne, ok, hrow]
    · simpa [eliminateOne, ok, hrow, GaussianState.emit] using
        applyRowOp_coeff_mulVec_injective state.system
          (.add row pivot (-state.system.coeff row pivot)) hrow injective
  · simpa [eliminateOne, ok]
theorem eliminateRows_coeff_mulVec_injective
    (pivot : Fin q) (rows : List (Fin q)) (state : GaussianState q)
    (injective : Function.Injective state.system.coeff.mulVec) :
    Function.Injective
      (eliminateRows pivot rows state).system.coeff.mulVec := by
  induction rows generalizing state with
  | nil => simpa [eliminateRows]
  | cons row rows ih =>
      change Function.Injective
        (eliminateRows pivot rows
          (eliminateOne pivot state row)).system.coeff.mulVec
      exact ih (state := eliminateOne pivot state row)
        (eliminateOne_coeff_mulVec_injective pivot row state injective)
theorem eliminateOne_system_coeff_of_ne
    (pivot row watched col : Fin q) (state : GaussianState q)
    (hne : watched ≠ row) :
    (eliminateOne pivot state row).system.coeff watched col =
      state.system.coeff watched col := by
  by_cases ok : state.ok = true
  · by_cases hrow : row = pivot
    · simp [eliminateOne, ok, hrow]
    · simp [eliminateOne, ok, hrow, GaussianState.emit,
        RationalSystem.applyRowOp, RowOp.transform, hne]
  · simp [eliminateOne, ok]
theorem eliminateOne_pivot_row
    (pivot row col : Fin q) (state : GaussianState q) :
    (eliminateOne pivot state row).system.coeff pivot col =
      state.system.coeff pivot col := by
  by_cases hrow : row = pivot
  · subst row
    simp [eliminateOne]
  · exact eliminateOne_system_coeff_of_ne pivot row pivot col state (Ne.symm hrow)
theorem eliminateRows_pivot_row
    (pivot col : Fin q) (rows : List (Fin q)) (state : GaussianState q) :
    (eliminateRows pivot rows state).system.coeff pivot col =
      state.system.coeff pivot col := by
  induction rows generalizing state with
  | nil => simp [eliminateRows]
  | cons row rows ih =>
      change (eliminateRows pivot rows
        (eliminateOne pivot state row)).system.coeff pivot col = _
      rw [ih, eliminateOne_pivot_row]
theorem eliminateRows_system_coeff_of_not_mem
    (pivot watched col : Fin q) (rows : List (Fin q))
    (state : GaussianState q) (notMem : watched ∉ rows) :
    (eliminateRows pivot rows state).system.coeff watched col =
      state.system.coeff watched col := by
  induction rows generalizing state with
  | nil => simp [eliminateRows]
  | cons row rows ih =>
      have hne : watched ≠ row := by
        intro h
        subst watched
        exact notMem (by simp)
      have hnotTail : watched ∉ rows := by
        intro h
        exact notMem (by simp [h])
      change (eliminateRows pivot rows
        (eliminateOne pivot state row)).system.coeff watched col = _
      rw [ih (state := eliminateOne pivot state row) hnotTail,
        eliminateOne_system_coeff_of_ne pivot row watched col state hne]
theorem eliminateOne_target_pivot_eq_zero
    (pivot row : Fin q) (state : GaussianState q)
    (ok : state.ok = true) (hrow : row ≠ pivot)
    (normalized : state.system.coeff pivot pivot = 1) :
    (eliminateOne pivot state row).system.coeff row pivot = 0 := by
  simp [eliminateOne, ok, hrow, GaussianState.emit,
    RationalSystem.applyRowOp, RowOp.transform, normalized]
theorem eliminateRows_finRange_pivot_column
    (pivot : Fin q) (state : GaussianState q)
    (ok : state.ok = true)
    (normalized : state.system.coeff pivot pivot = 1) :
    ∀ r : Fin q,
      (eliminateRows pivot (List.finRange q) state).system.coeff r pivot =
        if r = pivot then 1 else 0 := by
  intro r
  by_cases hr : r = pivot
  · subst r
    rw [if_pos rfl, eliminateRows_pivot_row]
    exact normalized
  · rw [if_neg hr]
    obtain ⟨before, after, hsplit⟩ :=
      List.mem_iff_append.mp (List.mem_finRange r)
    have hnodup : (before ++ r :: after).Nodup := by
      rw [← hsplit]
      exact List.nodup_finRange q
    have rNotMemAfter : r ∉ after :=
      (List.nodup_cons.mp
        (List.Nodup.of_append_right hnodup)).1
    let beforeState := eliminateRows pivot before state
    have beforeOk : beforeState.ok = true :=
      eliminateRows_ok pivot before state ok
    have beforeNormalized :
        beforeState.system.coeff pivot pivot = 1 := by
      simpa only [beforeState] using
        (eliminateRows_pivot_row pivot pivot before state).trans normalized
    let rowState := eliminateOne pivot beforeState r
    have rowZero : rowState.system.coeff r pivot = 0 := by
      exact eliminateOne_target_pivot_eq_zero pivot r beforeState
        beforeOk hr beforeNormalized
    have suffixUnchanged :
        (eliminateRows pivot after rowState).system.coeff r pivot =
          rowState.system.coeff r pivot :=
      eliminateRows_system_coeff_of_not_mem pivot r pivot after rowState
        rNotMemAfter
    have hfold :
        eliminateRows pivot (List.finRange q) state =
          eliminateRows pivot after rowState := by
      simp only [eliminateRows, hsplit, List.foldl_append, List.foldl_cons,
        beforeState, rowState]
    rw [hfold, suffixUnchanged, rowZero]
theorem processedColumns_succ_of_pivot_column
    (A : Matrix (Fin q) (Fin q) ℚ) (pivot : Fin q)
    (processed : ProcessedColumns A pivot.1)
    (pivotColumn : ∀ r : Fin q,
      A r pivot = if r = pivot then 1 else 0) :
    ProcessedColumns A (pivot.1 + 1) := by
  intro col hcol r
  by_cases hbefore : col.1 < pivot.1
  · exact processed col hbefore r
  · have hval : col.1 = pivot.1 := by omega
    have hcolPivot : col = pivot := Fin.ext hval
    subst col
    exact pivotColumn r
theorem pivotStep_invariant
    (state : GaussianState q) (pivot : Fin q)
    (ok : state.ok = true)
    (processed : ProcessedColumns state.system.coeff pivot.1)
    (injective : Function.Injective state.system.coeff.mulVec) :
    let next := pivotStep state pivot
    next.ok = true ∧
      ProcessedColumns next.system.coeff (pivot.1 + 1) ∧
      Function.Injective next.system.coeff.mulVec := by
  obtain ⟨row, found⟩ :=
    findPivot?_exists_of_injective state.system pivot processed injective
  have rowProperty := findPivot?_some_property state.system pivot row found
  let swapped := state.emit (.swap pivot row)
  have swappedValue :
      swapped.system.coeff pivot pivot = state.system.coeff row pivot := by
    simp [swapped, GaussianState.emit, RationalSystem.applyRowOp,
      RowOp.transform]
  have swappedNonzero : swapped.system.coeff pivot pivot ≠ 0 := by
    rw [swappedValue]
    exact rowProperty.2
  have swappedProcessed :
      ProcessedColumns swapped.system.coeff pivot.1 := by
    simpa only [swapped, GaussianState.emit] using
      processedColumns_apply_swap state.system processed pivot row
        (Nat.le_refl _) rowProperty.1
  have swappedInjective :
      Function.Injective swapped.system.coeff.mulVec := by
    simpa only [swapped, GaussianState.emit] using
      applyRowOp_coeff_mulVec_injective state.system (.swap pivot row)
        (by simp [RowOp.Valid]) injective
  let normalized := swapped.emit
    (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
  have normalizedOk : normalized.ok = true := by
    simp [normalized, swapped, GaussianState.emit, ok]
  have normalizedProcessed :
      ProcessedColumns normalized.system.coeff pivot.1 := by
    simpa only [normalized, GaussianState.emit] using
      processedColumns_apply_scale swapped.system swappedProcessed pivot
        (Nat.le_refl _) (swapped.system.coeff pivot pivot)⁻¹
  have normalizedInjective :
      Function.Injective normalized.system.coeff.mulVec := by
    simpa only [normalized, GaussianState.emit] using
      applyRowOp_coeff_mulVec_injective swapped.system
        (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
        (by simpa [RowOp.Valid] using inv_ne_zero swappedNonzero)
        swappedInjective
  have normalizedPivot : normalized.system.coeff pivot pivot = 1 := by
    simp [normalized, GaussianState.emit, RationalSystem.applyRowOp,
      RowOp.transform, swappedNonzero]
  let next := eliminateRows pivot (List.finRange q) normalized
  have nextOk : next.ok = true :=
    eliminateRows_ok pivot (List.finRange q) normalized normalizedOk
  have nextProcessedBefore :
      ProcessedColumns next.system.coeff pivot.1 :=
    eliminateRows_processedColumns pivot (List.finRange q) normalized
      (Nat.le_refl _) normalizedProcessed
  have nextInjective : Function.Injective next.system.coeff.mulVec :=
    eliminateRows_coeff_mulVec_injective pivot (List.finRange q)
      normalized normalizedInjective
  have nextPivotColumn : ∀ r : Fin q,
      next.system.coeff r pivot = if r = pivot then 1 else 0 := by
    exact eliminateRows_finRange_pivot_column pivot normalized normalizedOk
      normalizedPivot
  have nextProcessed :
      ProcessedColumns next.system.coeff (pivot.1 + 1) :=
    processedColumns_succ_of_pivot_column next.system.coeff pivot
      nextProcessedBefore nextPivotColumn
  have stepEq : pivotStep state pivot = next := by
    simp [pivotStep, ok, found, swapped, swappedNonzero, normalized, next]
  rw [stepEq]
  exact ⟨nextOk, nextProcessed, nextInjective⟩
def ConsecutiveFrom (k : Nat) (pivots : List (Fin q)) : Prop :=
  pivots.map (fun pivot ↦ pivot.1) =
    List.range' k pivots.length
theorem consecutiveFrom_cons
    {k : Nat} {pivot : Fin q} {pivots : List (Fin q)}
    (consecutive : ConsecutiveFrom k (pivot :: pivots)) :
    pivot.1 = k ∧ ConsecutiveFrom (k + 1) pivots := by
  unfold ConsecutiveFrom at consecutive ⊢
  simp only [List.map_cons, List.length_cons, List.range'_succ] at consecutive
  exact ⟨List.cons.inj consecutive |>.1, List.cons.inj consecutive |>.2⟩
theorem consecutiveFrom_finRange :
    ConsecutiveFrom 0 (List.finRange q) := by
  unfold ConsecutiveFrom
  rw [List.map_coe_finRange_eq_range, List.length_finRange,
    List.range_eq_range']
theorem foldl_pivotStep_invariant
    (pivots : List (Fin q)) (k : Nat)
    (consecutive : ConsecutiveFrom k pivots)
    (state : GaussianState q)
    (ok : state.ok = true)
    (processed : ProcessedColumns state.system.coeff k)
    (injective : Function.Injective state.system.coeff.mulVec) :
    let final := pivots.foldl pivotStep state
    final.ok = true ∧
      ProcessedColumns final.system.coeff (k + pivots.length) ∧
      Function.Injective final.system.coeff.mulVec := by
  induction pivots generalizing k state with
  | nil =>
      simpa using And.intro ok (And.intro processed injective)
  | cons pivot pivots ih =>
      obtain ⟨pivotValue, tailConsecutive⟩ :=
        consecutiveFrom_cons consecutive
      have processedAtPivot :
          ProcessedColumns state.system.coeff pivot.1 := by
        simpa only [pivotValue] using processed
      obtain ⟨stepOk, stepProcessed, stepInjective⟩ :=
        pivotStep_invariant state pivot ok processedAtPivot injective
      have stepProcessedAtNext :
          ProcessedColumns (pivotStep state pivot).system.coeff (k + 1) := by
        simpa only [pivotValue] using stepProcessed
      have tailResult := ih (k := k + 1)
        tailConsecutive (state := pivotStep state pivot)
        stepOk stepProcessedAtNext stepInjective
      have frontierEq : k + 1 + pivots.length =
          k + (pivots.length + 1) := by omega
      rw [frontierEq] at tailResult
      simpa only [List.foldl_cons, List.length_cons] using tailResult
theorem processedColumns_full_eq_one
    (A : Matrix (Fin q) (Fin q) ℚ)
    (processed : ProcessedColumns A q) :
    A = 1 := by
  ext r col
  rw [processed col col.isLt r]
  simp [Matrix.one_apply]
theorem runGaussian_ok_and_coeff_eq_one
    (system : RationalSystem q)
    (injective : Function.Injective system.coeff.mulVec) :
    (runGaussian system).ok = true ∧
      (runGaussian system).system.coeff = 1 := by
  let initial : GaussianState q :=
    { system := system, opsRev := [], ok := true }
  have initialProcessed : ProcessedColumns initial.system.coeff 0 := by
    intro col hcol
    omega
  have initialInjective :
      Function.Injective initial.system.coeff.mulVec := by
    simpa only [initial] using injective
  have result := foldl_pivotStep_invariant (List.finRange q) 0
    consecutiveFrom_finRange initial rfl initialProcessed initialInjective
  have result' :
      (runGaussian system).ok = true ∧
        ProcessedColumns (runGaussian system).system.coeff q ∧
        Function.Injective (runGaussian system).system.coeff.mulVec := by
    simpa only [runGaussian, initial, List.length_finRange,
      Nat.zero_add] using result
  exact ⟨result'.1,
    processedColumns_full_eq_one _ result'.2.1⟩
theorem replay_append
    (system : RationalSystem q) (first second : List (RowOp q)) :
    replay system (first ++ second) =
      replay (replay system first) second := by
  induction first generalizing system with
  | nil => rfl
  | cons op first ih =>
      simp only [List.cons_append, replay]
      exact ih (system.applyRowOp op)
def StateCertified (initial : RationalSystem q)
    (state : GaussianState q) : Prop :=
  TranscriptValid state.opsRev.reverse ∧
    replay initial state.opsRev.reverse = state.system
theorem initial_stateCertified (system : RationalSystem q) :
    StateCertified system
      ({ system := system, opsRev := [], ok := true } : GaussianState q) := by
  simp [StateCertified, TranscriptValid, replay]
theorem stateCertified_emit
    (initial : RationalSystem q) (state : GaussianState q) (op : RowOp q)
    (certified : StateCertified initial state) (valid : op.Valid) :
    StateCertified initial (state.emit op) := by
  constructor
  · change List.Forall RowOp.Valid (op :: state.opsRev).reverse
    rw [List.reverse_cons]
    rw [List.forall_append]
    exact ⟨certified.1, by simp [valid]⟩
  · unfold StateCertified at certified
    simp only [GaussianState.emit, List.reverse_cons]
    rw [replay_append, certified.2]
    rfl
theorem stateCertified_fail
    (initial : RationalSystem q) (state : GaussianState q)
    (certified : StateCertified initial state) :
    StateCertified initial state.fail := by
  simpa [StateCertified, GaussianState.fail] using certified
theorem eliminateOne_stateCertified
    (initial : RationalSystem q) (pivot row : Fin q)
    (state : GaussianState q)
    (certified : StateCertified initial state) :
    StateCertified initial (eliminateOne pivot state row) := by
  by_cases ok : state.ok = true
  · by_cases hrow : row = pivot
    · simpa [eliminateOne, ok, hrow]
    · simpa [eliminateOne, ok, hrow] using
        stateCertified_emit initial state
          (.add row pivot (-state.system.coeff row pivot)) certified hrow
  · simpa [eliminateOne, ok]
theorem eliminateRows_stateCertified
    (initial : RationalSystem q) (pivot : Fin q)
    (rows : List (Fin q)) (state : GaussianState q)
    (certified : StateCertified initial state) :
    StateCertified initial (eliminateRows pivot rows state) := by
  induction rows generalizing state with
  | nil => simpa [eliminateRows]
  | cons row rows ih =>
      change StateCertified initial
        (eliminateRows pivot rows (eliminateOne pivot state row))
      exact ih (state := eliminateOne pivot state row)
        (eliminateOne_stateCertified initial pivot row state certified)
theorem pivotStep_stateCertified
    (initial : RationalSystem q) (state : GaussianState q)
    (pivot : Fin q) (certified : StateCertified initial state) :
    StateCertified initial (pivotStep state pivot) := by
  by_cases ok : state.ok = true
  · cases found : findPivot? state.system pivot with
    | none =>
        simpa [pivotStep, ok, found] using
          stateCertified_fail initial state certified
    | some row =>
        let swapped := state.emit (.swap pivot row)
        have swappedCertified : StateCertified initial swapped := by
          exact stateCertified_emit initial state (.swap pivot row) certified
            (by simp [RowOp.Valid])
        by_cases value : swapped.system.coeff pivot pivot = 0
        · simpa [pivotStep, ok, found, swapped, value] using
            stateCertified_fail initial swapped swappedCertified
        · let normalized := swapped.emit
              (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
          have normalizedCertified : StateCertified initial normalized := by
            exact stateCertified_emit initial swapped
              (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
              swappedCertified
              (by simpa [RowOp.Valid] using inv_ne_zero value)
          simpa [pivotStep, ok, found, swapped, value, normalized] using
            eliminateRows_stateCertified initial pivot (List.finRange q)
              normalized normalizedCertified
  · simpa [pivotStep, ok]
theorem foldl_pivotStep_stateCertified
    (initial : RationalSystem q) (pivots : List (Fin q))
    (state : GaussianState q) (certified : StateCertified initial state) :
    StateCertified initial (pivots.foldl pivotStep state) := by
  induction pivots generalizing state with
  | nil => simpa
  | cons pivot pivots ih =>
      exact ih (state := pivotStep state pivot)
        (pivotStep_stateCertified initial state pivot certified)
theorem runGaussian_stateCertified (system : RationalSystem q) :
    StateCertified system (runGaussian system) := by
  exact foldl_pivotStep_stateCertified system (List.finRange q)
    ({ system := system, opsRev := [], ok := true } : GaussianState q)
    (initial_stateCertified system)
theorem generatorCompleteFor_of_coeff_mulVec_injective
    (system : RationalSystem q)
    (injective : Function.Injective system.coeff.mulVec) :
    GeneratorCompleteFor system := by
  let final := runGaussian system
  have finalProperties := runGaussian_ok_and_coeff_eq_one system injective
  have certified := runGaussian_stateCertified system
  have verified :
      system.verifyTranscript final.opsRev.reverse =
        some final.system.rhs := by
    unfold RationalSystem.verifyTranscript
    simp [final, certified.1, certified.2,
      finalProperties.2]
  refine ⟨final.system.rhs, ?_⟩
  unfold RationalSystem.solve? RationalSystem.generate
  simp [final, finalProperties.1, verified]
theorem anchorSystem_generatorCompleteFor
    {candidate : Nat}
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    GeneratorCompleteFor (anchorSystem A) := by
  apply generatorCompleteFor_of_coeff_mulVec_injective
  exact ExactAnchorSolver.normalMatrix_mulVec_injective A output valid
theorem solveAnchor?_eq_some_natCast
    {candidate : Nat}
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    solveAnchor? A = some (fun i ↦ (output.weight i : ℚ)) := by
  obtain ⟨x, accepted⟩ := anchorSystem_generatorCompleteFor A output valid
  have exactValue :=
    solveAnchor?_eq_natCast_of_some A output valid x accepted
  rw [exactValue] at accepted
  exact accepted
theorem solveAnchorNat?_eq_some
    {candidate : Nat}
    (A : IntegralAnchorInstance q)
    (output : IntegralAnchorInstance.Output q candidate)
    (valid : A.Valid output) :
    solveAnchorNat? A = some output.weight := by
  unfold solveAnchorNat?
  rw [solveAnchor?_eq_some_natCast A output valid]
  simp [ExactAnchorSolver.rationalVectorToNat?_natCast]
end GaussianGeneratorCompleteness
end DirectedCounting
end
section
namespace Counting.StoredGaussian
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem
variable {q : Nat}
def materialize (system : RationalSystem q) : RationalSystem q :=
  let matrix := Array.ofFn (fun i : Fin q => Array.ofFn (system.coeff i))
  let vector := Array.ofFn system.rhs
  { coeff := fun i j => (matrix[i.val]?.getD #[])[j.val]?.getD 0
    rhs := fun i => vector[i.val]?.getD 0 }
@[simp] theorem materialize_eq (system : RationalSystem q) : materialize system = system := by
  cases system
  simp [materialize]
def emit (state : GaussianState q) (op : RowOp q) : GaussianState q :=
  { state with system := materialize (state.system.applyRowOp op), opsRev := op :: state.opsRev }
@[simp] theorem emit_eq (state : GaussianState q) (op : RowOp q) :
    emit state op = state.emit op := by simp [emit, GaussianState.emit]
def eliminateOne (pivot : Fin q) (state : GaussianState q) (row : Fin q) : GaussianState q :=
  if state.ok then
    if row = pivot then state
    else emit state (.add row pivot (-state.system.coeff row pivot))
  else state
@[simp] theorem eliminateOne_eq (pivot : Fin q) (state : GaussianState q) (row : Fin q) :
    eliminateOne pivot state row = RationalSystem.eliminateOne pivot state row := by
  simp [eliminateOne, RationalSystem.eliminateOne]
def eliminateRows (pivot : Fin q) (rows : List (Fin q)) (state : GaussianState q) : GaussianState q :=
  rows.foldl (eliminateOne pivot) state
@[simp] theorem eliminateRows_eq (pivot : Fin q) (rows : List (Fin q)) (state : GaussianState q) :
    eliminateRows pivot rows state = RationalSystem.eliminateRows pivot rows state := by
  have equal : eliminateOne pivot = RationalSystem.eliminateOne pivot :=
    funext (fun state => funext (fun row => eliminateOne_eq pivot state row))
  rw [eliminateRows, RationalSystem.eliminateRows, equal]
def pivotStep (state : GaussianState q) (pivot : Fin q) : GaussianState q :=
  if state.ok then
    match findPivot? state.system pivot with
    | none => state.fail
    | some row =>
        let swapped := emit state (.swap pivot row)
        let value := swapped.system.coeff pivot pivot
        if value = 0 then swapped.fail
        else eliminateRows pivot (List.finRange q) (emit swapped (.scale pivot value⁻¹))
  else state
@[simp] theorem pivotStep_eq (state : GaussianState q) (pivot : Fin q) :
    pivotStep state pivot = RationalSystem.pivotStep state pivot := by
  simp only [pivotStep, RationalSystem.pivotStep, emit_eq, eliminateRows_eq]
  try rfl
def runGaussian (system : RationalSystem q) : GaussianState q :=
  (List.finRange q).foldl pivotStep { system := materialize system, opsRev := [], ok := true }
@[simp] theorem runGaussian_eq (system : RationalSystem q) :
    runGaussian system = RationalSystem.runGaussian system := by
  have equal : (pivotStep : GaussianState q → Fin q → GaussianState q) = RationalSystem.pivotStep :=
    funext (fun state => funext (fun pivot => pivotStep_eq state pivot))
  simp only [runGaussian, RationalSystem.runGaussian, materialize_eq, equal]
def replay (system : RationalSystem q) : List (RowOp q) → RationalSystem q
  | [] => system
  | op :: ops => replay (materialize (system.applyRowOp op)) ops
@[simp] theorem replay_eq (system : RationalSystem q) (ops : List (RowOp q)) :
    replay system ops = system.replay ops := by
  induction ops generalizing system with
  | nil => rfl
  | cons op ops ih => simp only [replay, RationalSystem.replay, materialize_eq, ih]
def verifyTranscript (system : RationalSystem q) (ops : List (RowOp q)) : Option (Fin q → ℚ) :=
  let final := replay (materialize system) ops
  if TranscriptValid ops ∧ final.coeff = 1 then some final.rhs else none
@[simp] theorem verifyTranscript_eq (system : RationalSystem q) (ops : List (RowOp q)) :
    verifyTranscript system ops = system.verifyTranscript ops := by
  simp only [verifyTranscript, RationalSystem.verifyTranscript, materialize_eq, replay_eq]
def solve? (system : RationalSystem q) : Option (Fin q → ℚ) :=
  let final := runGaussian system
  if final.ok then verifyTranscript system final.opsRev.reverse else none
@[simp] theorem solve_eq (system : RationalSystem q) : solve? system = system.solve? := by
  simp only [solve?, RationalSystem.solve?, RationalSystem.generate, runGaussian_eq, verifyTranscript_eq] <;> rfl
theorem transcript_length_le (system : RationalSystem q) :
    (runGaussian system).opsRev.length ≤ q * (q+2) := by
  rw [runGaussian_eq]
  exact runGaussian_opsRev_length_le system
end Counting.StoredGaussian
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open DirectedCounting.VerifiedGaussianAnchorSolver
open scoped Matrix BigOperators
theorem gram_kernel {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ)
    (x : Fin n → ℚ) :
    (Aᵀ * A) *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
  constructor
  · intro h
    have hz : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
      rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, h]
      simp
    exact dotProduct_self_eq_zero.mp hz
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
theorem gram_injective_iff {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ) :
    Function.Injective (Aᵀ * A).mulVec ↔ Function.Injective A.mulVec := by
  constructor
  · intro h x y hxy
    apply h
    simpa only [← Matrix.mulVec_mulVec] using congrArg Aᵀ.mulVec hxy
  · intro h x y hxy
    apply h
    have hsub : (Aᵀ * A) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have original := (gram_kernel A (x-y)).mp hsub
    simpa only [Matrix.mulVec_sub, sub_eq_zero] using original
structure Node where
  level : Nat
  parent : Option Nat
  leader : Bool
  degree : Nat
  incoming : List (Nat × Nat)
deriving DecidableEq, BEq, Repr, Inhabited
structure Vista where
  nodes : Array Node
  bottom : Nat
deriving DecidableEq, BEq, Repr, Inhabited
def Vista.node (v : Vista) (i : Nat) : Node := v.nodes[i]?.getD default
def initialVista (leader : Bool) : Vista := ⟨#[⟨0, none, leader, 0, []⟩], 0⟩
def addCount (index count : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => if count == 0 then [] else [(index, count)]
  | (i, c) :: rest =>
      if count == 0 then (i, c) :: rest
      else if index == i then (i, c + count) :: rest
      else if index < i then (index, count) :: (i, c) :: rest
      else (i, c) :: addCount index count rest
def countFrom (node : Node) (source : Nat) : Nat :=
  ((node.incoming.find? fun edge => edge.1 == source).map Prod.snd).getD 0
def referenceMap (mapping : Array Nat) (node : Node) : Node :=
  { node with
    parent := node.parent.map (fun i => mapping[i]?.getD 0)
    incoming := node.incoming.foldl
      (fun acc edge => addCount (mapping[edge.1]?.getD 0) edge.2 acc) [] }
def Node.key (node : Node) : List Nat :=
  [node.level, if node.leader then 1 else 0,
    node.parent.map (· + 1) |>.getD 0, node.degree] ++
      node.incoming.flatMap (fun edge => [edge.1, edge.2])
def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then lexLE xs ys else x < y
def intern (nodes : Array Node) (node : Node) : Array Node × Nat :=
  match (List.range nodes.size).find? (fun i => nodes[i]?.getD default == node) with
  | some index => (nodes, index)
  | none => (nodes.push node, nodes.size)
def importVista (pool : Array Node) (source : Vista) : Array Node × Array Nat :=
  source.nodes.foldl (fun state node =>
    let (nodes, mapping) := state
    let (next, index) := intern nodes (referenceMap mapping node)
    (next, mapping.push index)) (pool, #[])
def canonicalize (vista : Vista) : Vista := Id.run do
  let mut result : Array Node := #[]
  let mut mapping : Array Nat := Array.replicate vista.nodes.size 0
  let maxLevel := vista.nodes.foldl (fun n node => max n node.level) 0
  for level in List.range (maxLevel + 1) do
    let atLevel := (List.range vista.nodes.size).filter
      (fun i => (vista.node i).level == level)
    let ordered := atLevel.mergeSort (fun i j =>
      lexLE (referenceMap mapping (vista.node i)).key
        (referenceMap mapping (vista.node j)).key)
    for index in ordered do
      let node := referenceMap mapping (vista.node index)
      let (next, newIndex) := intern result node
      result := next
      mapping := mapping.set! index newIndex
  return ⟨result, mapping[vista.bottom]?.getD 0⟩
def levelNodes (vista : Vista) (level : Nat) : List Nat :=
  (List.range vista.nodes.size).filter (fun i => (vista.node i).level == level)
def children (vista : Vista) (parent level : Nat) : List Nat :=
  (levelNodes vista level).filter (fun i => (vista.node i).parent == some parent)
def countsSorted : List (Nat × Nat) → Bool
  | [] => true
  | (i, c) :: rest => c > 0 &&
      (rest.head?.map (fun edge => decide (i < edge.1)) |>.getD true) && countsSorted rest
def nodeValid (vista : Vista) (index : Nat) : Bool :=
  let node := vista.node index
  if node.level == 0 then
    node.parent.isNone && node.degree == 0 && node.incoming.isEmpty
  else match node.parent with
    | none => false
    | some parent =>
        parent < index && (vista.node parent).level + 1 == node.level &&
        (vista.node parent).leader == node.leader && countsSorted node.incoming &&
        node.incoming.all (fun edge => edge.1 < index &&
          (vista.node edge.1).level + 1 == node.level)
def closure (vista : Vista) : Array Bool := Id.run do
  let mut seen := (Array.replicate vista.nodes.size false).set! vista.bottom true
  for _ in List.range vista.nodes.size do
    for i in List.range vista.nodes.size do
      if seen[i]?.getD false then
        let node := vista.node i
        if let some parent := node.parent then seen := seen.set! parent true
        for edge in node.incoming do seen := seen.set! edge.1 true
  return seen
def Vista.valid (vista : Vista) : Bool :=
  vista.bottom < vista.nodes.size &&
  (List.range vista.nodes.size).all (nodeValid vista) &&
  vista.nodes.toList.eraseDups.length == vista.nodes.size &&
  (closure vista).all id
def updateVista? (old : Vista) (received : List (Vista × Nat))
    (outdegree : Nat) : Option Vista := do
  if !old.valid then none else do
    let previousRound := (old.node old.bottom).level
    if !received.all (fun message => message.2 > 0 && message.1.valid &&
        (message.1.node message.1.bottom).level == previousRound) then none else do
      let (start, oldMap) := importVista #[] old
      let ownBottom := oldMap[old.bottom]?.getD 0
      let (pool, incoming) := received.foldl (fun state message =>
        let (nodes, accumulated) := state
        let (next, mapping) := importVista nodes message.1
        (next, addCount (mapping[message.1.bottom]?.getD 0) message.2 accumulated))
        (start, [])
      let node : Node := ⟨previousRound + 1, some ownBottom,
        (old.node old.bottom).leader, outdegree, incoming⟩
      return canonicalize ⟨pool.push node, pool.size⟩
abbrev Equation := Array ℚ × ℚ
def normalSystem (width : Nat) (rows : List Equation) : RationalSystem width where
  coeff := fun i j => (rows.map (fun row =>
    (row.1[i.val]?.getD 0) * (row.1[j.val]?.getD 0))).sum
  rhs := fun i => (rows.map (fun row => (row.1[i.val]?.getD 0) * row.2)).sum
def solveLinear? (width : Nat) (rows : List Equation) : Option (Array ℚ) := do
  if !rows.all (fun row => row.1.size == width) then none else do
    let solution ← Counting.StoredGaussian.solve? (normalSystem width rows)
    if rows.all (fun row =>
        ((List.finRange width).map (fun i =>
          (row.1[i.val]?.getD 0) * solution i)).sum == row.2) then
      return ((List.finRange width).map solution).toArray
    else none
def positiveNaturals? (vector : Array ℚ) : Option (Array Nat) :=
  if vector.all (fun x => x.den == 1 && x.num > 0) then
    some (vector.map (fun x => x.num.toNat)) else none
def flat (vista : Vista) (level : Nat) : Bool :=
  level > 0 && !(levelNodes vista (level - 1)).isEmpty &&
  (levelNodes vista (level - 1)).all (fun parent =>
    (children vista parent level).length == 1)
def anchorRows (vista : Vista) (anchor leaders : Nat) : List Equation :=
  let current := levelNodes vista anchor
  let flow := (levelNodes vista (anchor - 1)).map (fun parent =>
    ((current.map (fun v =>
      (countFrom (vista.node v) parent : ℚ) -
        if (vista.node v).parent == some parent then (vista.node v).degree else 0)).toArray, 0))
  flow ++ [((current.map (fun v => if (vista.node v).leader then 1 else 0)).toArray,
    (leaders : ℚ))]
def ascend (vista : Vista) : Nat → Nat → Option Nat
  | 0, node => some node
  | steps + 1, node => (vista.node node).parent.bind (ascend vista steps)
structure AuditWitness where
  anchor : Nat
  weights : Array Nat
deriving Repr, BEq, DecidableEq
def propagateWeights (vista : Vista) (anchor : Nat) (natural : Array Nat) : Array Nat := Id.run do
  let mut weights := Array.replicate vista.nodes.size 0
  for entry in (levelNodes vista anchor).zip natural.toList do
    weights := weights.set! entry.1 entry.2
  for r in (List.range anchor).reverse do
    for node in levelNodes vista r do
      let total := ((children vista node (r+1)).map
        (fun child => weights[child]?.getD 0)).sum
      weights := weights.set! node total
  return weights
inductive SolverPlan (α : Type) where
  | done (result : α)
  | solve (width : Nat) (rows : List Equation) (next : Option (Array ℚ) → α)
def SolverPlan.eval {α : Type} : SolverPlan α → α
  | .done result => result
  | .solve width rows next => next (solveLinear? width rows)
def SolverPlan.widths {α : Type} : SolverPlan α → List Nat
  | .done _ => []
  | .solve width _ _ => [width]
def SolverPlan.map {α β : Type} (f : α → β) : SolverPlan α → SolverPlan β
  | .done result => .done (f result)
  | .solve width rows next => .solve width rows (fun result => f (next result))
@[simp] theorem SolverPlan.eval_map {α β : Type} (f : α → β) (plan : SolverPlan α) :
    (plan.map f).eval = f plan.eval := by cases plan <;> rfl
@[simp] theorem SolverPlan.widths_map {α β : Type} (f : α → β) (plan : SolverPlan α) :
    (plan.map f).widths = plan.widths := by cases plan <;> rfl
theorem SolverPlan.at_most_one {α : Type} (plan : SolverPlan α) :
    plan.widths.length ≤ 1 := by cases plan <;> simp [SolverPlan.widths]
def auditPrefix? (vista : Vista) (leaders candidate last : Nat) : Option Nat := do
  if !vista.valid || leaders == 0 || candidate < leaders || last == 0 ||
      (vista.node vista.bottom).level < last then none else do
    if !(levelNodes vista 0).any (fun i => (vista.node i).leader) then none else do
      if !(List.range (last + 1)).all (fun r =>
          (levelNodes vista r).length ≤ candidate) then none else do
        if !(List.range last).all (fun r =>
            (levelNodes vista r).all (fun i => !(children vista i (r+1)).isEmpty)) then none else
          ((List.range (last + 1)).reverse).find? (flat vista)
def auditSuffix? (vista : Vista) (candidate last anchor : Nat)
    (values : Option (Array ℚ)) : Option AuditWitness := do
  let values ← values
  let natural ← positiveNaturals? values
  if natural.toList.sum != candidate then none else do
    let weights := propagateWeights vista anchor natural
    if !(List.range anchor).all (fun r => r == 0 ||
        (levelNodes vista (r-1)).all (fun parent =>
          ((levelNodes vista r).map (fun v =>
            countFrom (vista.node v) parent * (weights[v]?.getD 0))).sum ==
          ((children vista parent r).map (fun v =>
            (vista.node v).degree * (weights[v]?.getD 0))).sum)) then none else do
      if !(levelNodes vista anchor).all (fun v =>
          ((levelNodes vista last).filter (fun descendant =>
            ascend vista (last-anchor) descendant == some v)).length ≤
            (weights[v]?.getD 0)) then none else
        return ⟨anchor, weights⟩
def auditPlan (vista : Vista) (leaders candidate last : Nat) : SolverPlan (Option AuditWitness) :=
  match auditPrefix? vista leaders candidate last with
  | none => .done none
  | some anchor => .solve (levelNodes vista anchor).length (anchorRows vista anchor leaders)
      (auditSuffix? vista candidate last anchor)
def audit? (vista : Vista) (leaders candidate last : Nat) : Option AuditWitness :=
  (auditPlan vista leaders candidate last).eval
theorem audit_unfold (vista : Vista) (leaders candidate last : Nat) :
    audit? vista leaders candidate last = do
  if !vista.valid || leaders == 0 || candidate < leaders || last == 0 ||
      (vista.node vista.bottom).level < last then none else do
    if !(levelNodes vista 0).any (fun i => (vista.node i).leader) then none else do
      if !(List.range (last + 1)).all (fun r =>
          (levelNodes vista r).length ≤ candidate) then none else do
        if !(List.range last).all (fun r =>
            (levelNodes vista r).all (fun i => !(children vista i (r+1)).isEmpty)) then none else do
          let anchor ← ((List.range (last + 1)).reverse).find? (flat vista)
          let values ← solveLinear? (levelNodes vista anchor).length
            (anchorRows vista anchor leaders)
          let natural ← positiveNaturals? values
          if natural.toList.sum != candidate then none else do
            let weights := propagateWeights vista anchor natural
            if !(List.range anchor).all (fun r => r == 0 ||
                (levelNodes vista (r-1)).all (fun parent =>
                  ((levelNodes vista r).map (fun v =>
                    countFrom (vista.node v) parent * (weights[v]?.getD 0))).sum ==
                  ((children vista parent r).map (fun v =>
                    (vista.node v).degree * (weights[v]?.getD 0))).sum)) then none else do
              if !(levelNodes vista anchor).all (fun v =>
                  ((levelNodes vista last).filter (fun descendant =>
                    ascend vista (last-anchor) descendant == some v)).length ≤
                    (weights[v]?.getD 0)) then none else
                return ⟨anchor, weights⟩ := by
  unfold audit? auditPlan auditPrefix?
  by_cases first : (!vista.valid || leaders == 0 || candidate < leaders || last == 0 ||
      (vista.node vista.bottom).level < last) = true
  · simp only [first, if_true]; rfl
  · simp only [first]
    by_cases second : (!(levelNodes vista 0).any (fun i => (vista.node i).leader)) = true
    · simp only [second, if_true]; rfl
    · simp only [second]
      by_cases third : (!(List.range (last + 1)).all (fun r =>
          (levelNodes vista r).length ≤ candidate)) = true
      · simp only [third, if_true]; rfl
      · simp only [third]
        by_cases fourth : (!(List.range last).all (fun r =>
            (levelNodes vista r).all (fun i => !(children vista i (r+1)).isEmpty))) = true
        · simp only [fourth, if_true]; rfl
        · simp only [fourth]
          cases ((List.range (last + 1)).reverse).find? (flat vista) <;> rfl
structure LocalState where
  leaders : Nat
  vista : Vista
  output : Option Nat
deriving Repr, BEq, DecidableEq
def initialState (leaders : Nat) (isLeader : Bool) : LocalState :=
  ⟨leaders, initialVista isLeader, none⟩
def candidateAt (leaders round : Nat) : Option (Nat × Nat) :=
  if leaders == 0 || round ≤ leaders then none
  else if leaders == 1 then
    if round % 2 == 1 then
      let candidate := (round + 1) / 2
      some (candidate, candidate)
    else none
  else if round % 2 == 0 then
    let candidate := round / 2 + 1
    if candidate > leaders then some (candidate, candidate - 1) else none
  else none
def scheduledPlan (leaders : Nat) (vista : Vista) : SolverPlan (Option Nat) :=
  let round := (vista.node vista.bottom).level
  if round == leaders &&
      !(levelNodes vista 0).any (fun i => !(vista.node i).leader) then .done (some leaders)
  else match candidateAt leaders round with
    | none => .done none
    | some (candidate, last) =>
        (auditPlan vista leaders candidate last).map
          (fun result => if result.isSome then some candidate else none)
def advancePlan (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) : SolverPlan (Option LocalState) :=
  if state.output.isSome then .done (some state)
  else if state.leaders == 0 then .done none
  else match updateVista? state.vista received outdegree with
    | none => .done none
    | some vista => (scheduledPlan state.leaders vista).map
        (fun output => some { state with vista := vista, output := output })
def advance? (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) : Option LocalState := (advancePlan state received outdegree).eval
theorem advance_unfold (state : LocalState) (received : List (Vista × Nat)) (outdegree : Nat) :
    advance? state received outdegree =   if state.output.isSome then some state else do
    if state.leaders == 0 then none else do
      let vista ← updateVista? state.vista received outdegree
      let round := (vista.node vista.bottom).level
      let output :=
        if round == state.leaders &&
            !(levelNodes vista 0).any (fun i => !(vista.node i).leader) then
          some state.leaders
        else match candidateAt state.leaders round with
          | none => none
          | some (candidate, last) =>
              if (audit? vista state.leaders candidate last).isSome then some candidate else none
      return { state with vista := vista, output := output }
 := by
  unfold advance? advancePlan
  split
  · rfl
  · split
    · rfl
    · cases updateVista? state.vista received outdegree with
      | none => rfl
      | some vista =>
          simp only [SolverPlan.eval_map, scheduledPlan]
          dsimp only [bind, pure]
          rw [Option.bind_some]
          split
          · rfl
          · cases candidateAt state.leaders (vista.node vista.bottom).level with
            | none => rfl
            | some pair => simp only [SolverPlan.eval_map]; rfl
theorem advance_halted (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) (h : state.output.isSome = true) :
    advance? state received outdegree = some state := by
  simp [advance_unfold, h]
end Counting.Executable
end
section
namespace Counting.Machine
inductive Symbol where
  | blank | zero | one | separator | mark
  deriving DecidableEq, Repr, Inhabited
instance : Fintype Symbol :=
  ⟨{Symbol.blank, Symbol.zero, Symbol.one, Symbol.separator, Symbol.mark}, by intro x; cases x <;> decide⟩
def bitSymbol (bit : Bool) : Symbol := if bit then .one else .zero
@[simp] theorem bitSymbol_ne_blank (bit : Bool) : bitSymbol bit ≠ .blank := by cases bit <;> decide
theorem bitSymbol_injective : Function.Injective bitSymbol := by
  intro a b equal
  cases a <;> cases b <;> cases equal <;> rfl
structure Program where
  states : Nat
  code : Turing.TM0.Machine Symbol (Fin (states + 1))
  accept : Fin (states + 1) → Bool
abbrev Control (program : Program) := Fin (program.states + 1)
@[simp] theorem alphabet_card : Fintype.card Symbol = 5 := by decide
@[simp] theorem control_card (program : Program) : Fintype.card (Control program) = program.states + 1 := Fintype.card_fin _
theorem control_supported (program : Program) : Turing.TM0.Supports program.code Set.univ :=
  Turing.TM0.univ_supports program.code
structure Tape where
  left : List Symbol
  head : Symbol
  right : List Symbol
  deriving DecidableEq, Repr
def Tape.ofWord (word : List Symbol) : Tape := ⟨[], word.headD .blank, word.tail⟩
def Tape.write (tape : Tape) (symbol : Symbol) : Tape := { tape with head := symbol }
def Tape.move (tape : Tape) : Turing.Dir → Tape
  | .left => ⟨tape.left.tail, tape.left.headD .blank, tape.head :: tape.right⟩
  | .right => ⟨tape.head :: tape.left, tape.right.headD .blank, tape.right.tail⟩
def Tape.denotes (tape : Tape) : Turing.Tape Symbol :=
  ⟨tape.head, Turing.ListBlank.mk tape.left, Turing.ListBlank.mk tape.right⟩
@[simp] theorem Tape.denotes_write (tape : Tape) (symbol : Symbol) :
    (tape.write symbol).denotes = tape.denotes.write symbol := rfl
@[simp] theorem Tape.denotes_move (tape : Tape) (direction : Turing.Dir) :
    (tape.move direction).denotes = tape.denotes.move direction := by
  cases direction <;> cases tape with
  | mk left head right =>
      cases left <;> cases right <;> rfl
@[simp] theorem Tape.denotes_ofWord (word : List Symbol) :
    (Tape.ofWord word).denotes = Turing.Tape.mk₁ word := by
  cases word <;> rfl
structure Config (program : Program) where
  control : Control program
  tape : Tape
def Config.denotes {program : Program} (config : Config program) :
    Turing.TM0.Cfg Symbol (Control program) := ⟨config.control, config.tape.denotes⟩
def initial (program : Program) (input : List Bool) : Config program :=
  ⟨0, Tape.ofWord (input.map bitSymbol)⟩
def step (program : Program) (config : Config program) : Option (Config program) :=
  (program.code config.control config.tape.head).map (fun (control, action) =>
    ⟨control, match action with
      | .move direction => config.tape.move direction
      | .write symbol => config.tape.write symbol⟩)
theorem step_simulates (program : Program) (config : Config program) :
    (step program config).map Config.denotes = Turing.TM0.step program.code config.denotes := by
  simp only [step, Turing.TM0.step, Config.denotes, Tape.denotes]
  cases hnext : program.code config.control config.tape.head with
  | none => rfl
  | some result =>
      rcases result with ⟨q, action⟩
      cases action with
      | move direction =>
          change some (⟨q, (config.tape.move direction).denotes⟩ : Turing.TM0.Cfg Symbol (Control program)) =
            some ⟨q, config.tape.denotes.move direction⟩
          rw [Tape.denotes_move]
      | write symbol => rfl
def run {Config : Type*} (transition : Config → Option Config) : Nat → Config → Option Config
  | 0, config => some config
  | steps + 1, config => (transition config).bind (run transition steps)
@[simp] theorem run_zero {Config : Type*} (transition : Config → Option Config) (config : Config) :
    run transition 0 config = some config := rfl
theorem run_add {Config : Type*} (transition : Config → Option Config) (a b : Nat) (config : Config) :
    run transition (a + b) config = (run transition a config).bind (run transition b) := by
  induction a generalizing config with
  | zero => simp only [Nat.zero_add, run, Option.bind_some]
  | succ a ih =>
      simp only [Nat.succ_add, run, ih, Option.bind_assoc]
theorem run_simulation {A B : Type*} (left : A → Option A) (right : B → Option B) (decode : A → B)
    (simulation : ∀ a, (left a).map decode = right (decode a)) (steps : Nat) (config : A) :
    (run left steps config).map decode = run right steps (decode config) := by
  induction steps generalizing config with
  | zero => rfl
  | succ steps ih =>
      simp only [run]
      rw [← simulation config]
      cases hnext : left config with
      | none => rfl
      | some next => simpa only [Option.map_some, Option.bind_some] using ih next
theorem run_simulates (program : Program) (steps : Nat) (config : Config program) :
    (run (step program) steps config).map Config.denotes =
      run (Turing.TM0.step program.code) steps config.denotes :=
  run_simulation _ _ _ (step_simulates program) steps config
theorem run_reaches {Config : Type*} (transition : Config → Option Config) (steps : Nat)
    (first last : Config) (success : run transition steps first = some last) :
    StateTransition.Reaches transition first last := by
  induction steps generalizing first with
  | zero => exact Option.some.inj success ▸ Relation.ReflTransGen.refl
  | succ steps ih =>
      cases hnext : transition first with
      | none => simp only [run, hnext, Option.bind_none] at success; contradiction
      | some next =>
          have tail : run transition steps next = some last := by
            simpa only [run, hnext, Option.bind_some] using success
          exact Relation.ReflTransGen.head hnext (ih next tail)
def HaltsAt (program : Program) (input : List Bool) (steps : Nat) (output : Config program) : Prop :=
  run (step program) steps (initial program input) = some output ∧ step program output = none
def Accepts (program : Program) (input : List Bool) : Prop :=
  ∃ steps output, HaltsAt program input steps output ∧ program.accept output.control = true
theorem terminal_unique {Config : Type*} (transition : Config → Option Config)
    (first final₁ final₂ : Config) (steps₁ steps₂ : Nat)
    (run₁ : run transition steps₁ first = some final₁) (halt₁ : transition final₁ = none)
    (run₂ : run transition steps₂ first = some final₂) (halt₂ : transition final₂ = none) :
    final₁ = final₂ := by
  induction steps₁ generalizing first steps₂ with
  | zero =>
      have equal : first = final₁ := Option.some.inj run₁
      subst first
      cases steps₂ with
      | zero => exact Option.some.inj run₂
      | succ steps₂ => simp only [run, halt₁, Option.bind_none] at run₂; contradiction
  | succ steps₁ ih =>
      cases hnext : transition first with
      | none => simp only [run, hnext, Option.bind_none] at run₁; contradiction
      | some next =>
          have tail₁ : run transition steps₁ next = some final₁ := by
            simpa only [run, hnext, Option.bind_some] using run₁
          cases steps₂ with
          | zero =>
              have equal : first = final₂ := Option.some.inj run₂
              rw [equal, halt₂] at hnext
              contradiction
          | succ steps₂ =>
              have tail₂ : run transition steps₂ next = some final₂ := by
                simpa only [run, hnext, Option.bind_some] using run₂
              exact ih next steps₂ tail₁ tail₂
theorem HaltsAt.unique {program : Program} {input : List Bool} {steps₁ steps₂ : Nat}
    {final₁ final₂ : Config program} (first : HaltsAt program input steps₁ final₁)
    (second : HaltsAt program input steps₂ final₂) : final₁ = final₂ :=
  terminal_unique _ _ _ _ _ _ first.1 first.2 second.1 second.2
theorem accepts_iff_of_halts {program : Program} {input : List Bool} {steps : Nat}
    {output : Config program} (halted : HaltsAt program input steps output) :
    Accepts program input ↔ program.accept output.control = true := by
  constructor
  · rintro ⟨otherSteps, otherOutput, otherHalts, accepted⟩
    exact otherHalts.unique halted ▸ accepted
  · exact fun accepted => ⟨steps, output, halted, accepted⟩
theorem haltsAt_tm0 {program : Program} {input : List Bool} {steps : Nat} {output : Config program}
    (halted : HaltsAt program input steps output) :
    run (Turing.TM0.step program.code) steps (Turing.TM0.init (input.map bitSymbol)) = some output.denotes ∧
      Turing.TM0.step program.code output.denotes = none := by
  constructor
  · have same := run_simulates program steps (initial program input)
    rw [halted.1] at same
    simpa only [initial, Config.denotes, Tape.denotes_ofWord, Option.map_some, Turing.TM0.init, Fin.default_eq_zero] using same.symm
  · rw [← step_simulates program output, halted.2]
    rfl
end Counting.Machine
end
section
namespace Counting.Encoding
def value : List Bool → Nat
  | [] => 0
  | bit :: bits => Nat.bit bit (value bits)
@[simp] theorem value_bits (n : Nat) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit bit n admissible ih => rw [Nat.bits_append_bit n bit admissible, value, ih]
theorem bits_injective : Function.Injective Nat.bits := fun _ _ same => by
  simpa only [value_bits] using congrArg value same
theorem bits_length (n : Nat) : n.bits.length = n.size := Nat.size_eq_bits_len n
theorem bits_length_le_iff (n bound : Nat) : n.bits.length ≤ bound ↔ n < 2 ^ bound := by
  rw [bits_length, Nat.size_le]
def frame : List Bool → List Bool
  | [] => [false]
  | bit :: bits => true :: bit :: frame bits
def unframe : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: bit :: rest => (unframe rest).map (fun (bits, suffix) => (bit :: bits, suffix))
  | _ => none
@[simp] theorem unframe_frame (bits suffix : List Bool) :
    unframe (frame bits ++ suffix) = some (bits, suffix) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [frame, List.cons_append, unframe, ih, Option.map_some]
@[simp] theorem frame_length (bits : List Bool) : (frame bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [frame, List.length_cons, ih]; omega
structure Codec (α : Type) where
  encode : α → List Bool
  decode : List Bool → Option (α × List Bool)
  roundtrip : ∀ value suffix, decode (encode value ++ suffix) = some (value, suffix)
theorem Codec.injective {α : Type} (codec : Codec α) : Function.Injective codec.encode := by
  intro a b same
  have := congrArg (fun bits => codec.decode (bits ++ [])) same
  simpa only [codec.roundtrip, Option.some.injEq, Prod.mk.injEq, and_true] using this
def Codec.decodeExact {α : Type} (codec : Codec α) (input : List Bool) : Option α :=
  match codec.decode input with
  | none => none
  | some (value, suffix) =>
      if suffix = [] ∧ codec.encode value = input then some value else none
theorem Codec.decodeExact_iff {α : Type} (codec : Codec α) (input : List Bool) (value : α) :
    codec.decodeExact input = some value ↔ codec.encode value = input := by
  constructor
  · unfold Codec.decodeExact
    cases decoded : codec.decode input with
    | none => simp
    | some pair =>
        rcases pair with ⟨other, suffix⟩
        dsimp only
        split_ifs with checked
        · intro equal
          exact Option.some.inj equal ▸ checked.2
        · simp
  · intro equal
    subst input
    have decoded : codec.decode (codec.encode value) = some (value, []) := by
      simpa only [List.append_nil] using codec.roundtrip value []
    simp only [Codec.decodeExact, decoded, and_self, ite_true]
def transport {α β : Type} (codec : Codec α) (encode : β → α) (decode : α → β)
    (inverse : ∀ value, decode (encode value) = value) : Codec β where
  encode value := codec.encode (encode value)
  decode input := (codec.decode input).map (fun (value, rest) => (decode value, rest))
  roundtrip value suffix := by simp only [codec.roundtrip, Option.map_some, inverse]
def natural : Codec Nat where
  encode n := frame n.bits
  decode input := (unframe input).map (fun (bits, suffix) => (value bits, suffix))
  roundtrip n suffix := by simp only [unframe_frame, Option.map_some, value_bits]
@[simp] theorem natural_length (n : Nat) : (natural.encode n).length = 2 * n.size + 1 := by
  exact (frame_length n.bits).trans (by rw [bits_length])
def boolean : Codec Bool where
  encode bit := [bit]
  decode input := match input with | [] => none | bit :: rest => some (bit, rest)
  roundtrip _ _ := rfl
def product {α β : Type} (first : Codec α) (second : Codec β) : Codec (α × β) where
  encode pair := first.encode pair.1 ++ second.encode pair.2
  decode input := do
    let (a, rest) ← first.decode input
    let (b, suffix) ← second.decode rest
    pure ((a, b), suffix)
  roundtrip pair suffix := by
    simp only [List.append_assoc, first.roundtrip, second.roundtrip, bind, pure, Option.bind_some]
def sequence {α : Type} (codec : Codec α) : List α → List Bool
  | [] => []
  | head :: tail => codec.encode head ++ sequence codec tail
def parseCount {α : Type} (codec : Codec α) : Nat → List Bool → Option (List α × List Bool)
  | 0, input => some ([], input)
  | count + 1, input => do
      let (head, rest) ← codec.decode input
      let (tail, suffix) ← parseCount codec count rest
      pure (head :: tail, suffix)
@[simp] theorem parseCount_sequence {α : Type} (codec : Codec α) (values : List α) (suffix : List Bool) :
    parseCount codec values.length (sequence codec values ++ suffix) = some (values, suffix) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.length_cons, sequence, List.append_assoc, parseCount, codec.roundtrip,
        bind, pure, Option.bind_some, ih]
def list {α : Type} (codec : Codec α) : Codec (List α) where
  encode values := natural.encode values.length ++ sequence codec values
  decode input := do
    let (count, rest) ← natural.decode input
    parseCount codec count rest
  roundtrip values suffix := by
    simp only [List.append_assoc, natural.roundtrip, bind, Option.bind_some, parseCount_sequence]
theorem sequence_length {α : Type} (codec : Codec α) (values : List α) :
    (sequence codec values).length = (values.map (fun a => (codec.encode a).length)).sum := by
  induction values with
  | nil => rfl
  | cons head tail ih => simp only [sequence, List.length_append, ih, List.map_cons, List.sum_cons]
theorem list_length {α : Type} (codec : Codec α) (values : List α) :
    ((list codec).encode values).length = 2 * values.length.size + 1 +
      (values.map (fun a => (codec.encode a).length)).sum := by
  simp only [list, List.length_append, natural_length, sequence_length]
theorem natural_list_length_le (values : List Nat) (bound : Nat)
    (bounded : ∀ value ∈ values, value ≤ bound) :
    ((list natural).encode values).length ≤
      2 * values.length.size + 1 + values.length * (2 * bound.size + 1) := by
  rw [list_length]
  apply Nat.add_le_add_left
  induction values with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, le_refl]
  | cons head tail ih =>
      have hhead := Nat.size_le_size (bounded head List.mem_cons_self)
      have htail := ih (fun value member => bounded value (List.mem_cons_of_mem head member))
      simp only [List.map_cons, List.sum_cons, natural_length, List.length_cons]
      simp only [natural_length] at htail
      nlinarith
def pairWords (first second : List Bool) : List Bool := frame first ++ second
theorem pairWords_injective : Function.Injective (fun pair : List Bool × List Bool =>
    pairWords pair.1 pair.2) := by
  intro a b equal
  have := congrArg unframe equal
  simpa only [pairWords, unframe_frame, Option.some.injEq, Prod.eta] using this
theorem pairWords_length (first second : List Bool) :
    (pairWords first second).length = 2 * first.length + 1 + second.length := by
  simp only [pairWords, List.length_append, frame_length]
end Counting.Encoding
end
section
namespace Counting.StackMachine
open Machine
open scoped BigOperators
inductive Instruction (registers states : ℕ) where
  | halt
  | jump (next : Fin states)
  | push (register : Fin registers) (bit : Bool) (next : Fin states)
  | pop (register : Fin registers) (empty zero one : Fin states)
deriving DecidableEq, Repr
structure Program where
  extraRegisters : ℕ
  states : ℕ
  code : Fin (states+1) → Instruction (extraRegisters+2) (states+1)
abbrev Register (program : Program) := Fin (program.extraRegisters+2)
abbrev Control (program : Program) := Fin (program.states+1)
structure Config (program : Program) where
  control : Control program
  store : Register program → List Bool
def initial (program : Program) (input : List Bool) : Config program :=
  ⟨0, fun register => if register = 0 then input else []⟩
def step (program : Program) (config : Config program) : Option (Config program) :=
  match program.code config.control with
  | .halt => none
  | .jump next => some {config with control := next}
  | .push register bit next =>
      some ⟨next, Function.update config.store register (bit::config.store register)⟩
  | .pop register empty zero one =>
      match config.store register with
      | [] => some {config with control := empty}
      | bit::rest => some ⟨if bit then one else zero, Function.update config.store register rest⟩
def Config.dataLength {program : Program} (config : Config program) : ℕ :=
  ∑ register, (config.store register).length
def HaltsAt (program : Program) (input : List Bool) (steps : ℕ) (output : Config program) : Prop :=
  Machine.run (step program) steps (initial program input) = some output ∧ step program output = none
def ComputesIn (program : Program) (function : List Bool → List Bool) (bound : ℕ → ℕ) : Prop :=
  ∀ input, ∃ steps output, steps ≤ bound input.length ∧ HaltsAt program input steps output ∧ output.store 1 = function input
theorem initial_dataLength (program : Program) (input : List Bool) :
    (initial program input).dataLength = input.length := by
  simp only [Config.dataLength, initial]
  simp_rw [apply_ite List.length]
  simp
theorem update_length_le {registers : ℕ} (store : Fin registers → List Bool)
    (register : Fin registers) (value : List Bool) (bounded : value.length ≤ (store register).length+1) :
    (∑ i, ((Function.update store register value) i).length) ≤ (∑ i, (store i).length)+1 := by
  calc
    _ ≤ ∑ i, ((store i).length + if i = register then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases same : i = register
      · subst i
        simpa using bounded
      · simp [same]
    _ = _ := by simp [Finset.sum_add_distrib]
theorem step_dataLength {program : Program} (config next : Config program)
    (transition : step program config = some next) : next.dataLength ≤ config.dataLength+1 := by
  unfold step at transition
  cases instruction : program.code config.control with
  | halt => simp [instruction] at transition
  | jump target =>
      simp only [instruction, Option.some.injEq] at transition
      subst next
      exact Nat.le_succ _
  | push register bit target =>
      simp only [instruction, Option.some.injEq] at transition
      subst next
      exact update_length_le _ _ _ (by simp)
  | pop register empty zero one =>
      cases contents : config.store register with
      | nil =>
          simp only [instruction, contents, Option.some.injEq] at transition
          subst next
          exact Nat.le_succ _
      | cons bit rest =>
          simp only [instruction, contents, Option.some.injEq] at transition
          subst next
          exact update_length_le _ _ _ (by simp only [contents, List.length_cons]; omega)
theorem run_dataLength {program : Program} (first last : Config program) (steps : ℕ)
    (executed : Machine.run (step program) steps first = some last) :
    last.dataLength ≤ first.dataLength+steps := by
  induction steps generalizing first with
  | zero =>
      have equal : first = last := Option.some.inj executed
      subst first
      exact le_rfl
  | succ steps ih =>
      cases transition : step program first with
      | none => simp only [Machine.run, transition, Option.bind_none] at executed; contradiction
      | some next =>
          have tail : Machine.run (step program) steps next = some last := by
            simpa only [Machine.run, transition, Option.bind_some] using executed
          have bound := ih next tail
          have increase := step_dataLength first next transition
          omega
def block (bits : List Bool) : List Symbol := bits.map bitSymbol ++ [.separator]
def Config.encoded {program : Program} (config : Config program) : List Symbol :=
  .mark :: (List.finRange (program.extraRegisters+2)).flatMap (fun register => block (config.store register))
theorem block_length (bits : List Bool) : (block bits).length = bits.length+1 := by simp [block]
theorem block_ne_blank (bits : List Bool) : ∀ symbol ∈ block bits, symbol ≠ .blank := by
  intro symbol member
  simp only [block, List.mem_append, List.mem_map, List.mem_singleton] at member
  rcases member with ⟨bit, _, rfl⟩ | rfl
  · exact bitSymbol_ne_blank bit
  · decide
theorem block_ne_mark (bits : List Bool) : ∀ symbol ∈ block bits, symbol ≠ .mark := by
  intro symbol member
  simp only [block, List.mem_append, List.mem_map, List.mem_singleton] at member
  rcases member with ⟨bit, _, rfl⟩ | rfl
  · cases bit <;> decide
  · decide
theorem encoded_length {program : Program} (config : Config program) :
    config.encoded.length = config.dataLength+program.extraRegisters+3 := by
  simp only [Config.encoded, List.length_cons, List.length_flatMap, block_length,
    List.sum_map_add]
  simp only [← List.ofFn_eq_map, List.sum_ofFn, Config.dataLength, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]
  change config.dataLength+(program.extraRegisters+2)+1 = config.dataLength+program.extraRegisters+3
  omega
theorem encoded_ne_blank {program : Program} (config : Config program) :
    ∀ symbol ∈ config.encoded, symbol ≠ .blank := by
  intro symbol member
  simp only [Config.encoded, List.mem_cons, List.mem_flatMap] at member
  rcases member with rfl | ⟨register, _, member⟩
  · decide
  · exact block_ne_blank _ symbol member
end Counting.StackMachine
end
section
namespace Counting.StackMachine
structure Routine (extraRegisters : Nat) where
  states : Nat
  code : Fin (states+1) → Instruction (extraRegisters+2) (states+1)
abbrev Routine.program {registers : Nat} (routine : Routine registers) : Program :=
  ⟨registers,routine.states,routine.code⟩
abbrev Routine.ofProgram (program : Program) : Routine program.extraRegisters :=
  ⟨program.states,program.code⟩
def Instruction.relabel {registers states targets : Nat} (label : Fin states → Fin targets) :
    Instruction registers states → Instruction registers targets
  | .halt => .halt
  | .jump next => .jump (label next)
  | .push register bit next => .push register bit (label next)
  | .pop register empty zero one => .pop register (label empty) (label zero) (label one)
namespace Routine
def leftControl {registers : Nat} (first second : Routine registers) (control : Control first.program) :
    Fin (first.states+second.states+2) := ⟨control.val,by have bounded := control.isLt; change control.val < first.states+1 at bounded; omega⟩
def rightControl {registers : Nat} (first second : Routine registers) (control : Control second.program) :
    Fin (first.states+second.states+2) := ⟨first.states+1+control.val,by have bounded := control.isLt; change control.val < second.states+1 at bounded; omega⟩
def sequence {registers : Nat} (first second : Routine registers) : Routine registers where
  states := first.states+second.states+1
  code control :=
    if inside : control.val < first.states+1 then
      match first.code ⟨control.val,inside⟩ with
      | .halt => .jump (rightControl first second 0)
      | instruction => instruction.relabel (leftControl first second)
    else
      (second.code ⟨control.val-(first.states+1),by have := control.isLt; omega⟩).relabel (rightControl first second)
def leftConfig {registers : Nat} (first second : Routine registers) (config : Config first.program) :
    Config (sequence first second).program := ⟨leftControl first second config.control,config.store⟩
def rightConfig {registers : Nat} (first second : Routine registers) (config : Config second.program) :
    Config (sequence first second).program := ⟨rightControl first second config.control,config.store⟩
theorem sequence_left_code {registers : Nat} (first second : Routine registers) (control : Control first.program) :
    (sequence first second).code (leftControl first second control) =
      match first.code control with
      | .halt => .jump (rightControl first second 0)
      | instruction => instruction.relabel (leftControl first second) := by
  simp only [sequence,leftControl,dif_pos control.isLt]
theorem sequence_right_code {registers : Nat} (first second : Routine registers) (control : Control second.program) :
    (sequence first second).code (rightControl first second control) =
      (second.code control).relabel (rightControl first second) := by
  have outside : ¬first.states+1+control.val < first.states+1 := by omega
  simp only [sequence,rightControl,dif_neg outside,Nat.add_sub_cancel_left]
theorem left_step {registers : Nat} (first second : Routine registers) (config next : Config first.program)
    (success : step first.program config = some next) :
    step (sequence first second).program (leftConfig first second config) = some (leftConfig first second next) := by
  unfold step at success ⊢
  dsimp only [leftConfig,program] at success ⊢
  rw [sequence_left_code]
  cases instruction : first.code config.control with
  | halt => simp [instruction] at success
  | jump target =>
      simp only [instruction,Option.some.injEq] at success
      subst next
      rfl
  | push register bit target =>
      simp only [instruction,Option.some.injEq] at success
      subst next
      rfl
  | pop register empty zero one =>
      cases contents : config.store register with
      | nil =>
          simp only [instruction,contents,Option.some.injEq] at success
          subst next
          simp only [Instruction.relabel,contents]
      | cons bit rest =>
          simp only [instruction,contents,Option.some.injEq] at success
          subst next
          cases bit <;> simp only [Instruction.relabel,contents,ite_true,Bool.false_eq_true,if_false,↓reduceIte]
theorem left_halt {registers : Nat} (first second : Routine registers) (config : Config first.program)
    (halted : step first.program config = none) :
    step (sequence first second).program (leftConfig first second config) =
      some (rightConfig first second ⟨0,config.store⟩) := by
  have stop : first.code config.control = .halt := by
    cases instruction : first.code config.control <;> simp_all [step,program]
    split at halted <;> contradiction
  unfold step
  dsimp only [leftConfig,program]
  rw [sequence_left_code,stop]
  rfl
theorem right_step {registers : Nat} (first second : Routine registers) (config : Config second.program) :
    step (sequence first second).program (rightConfig first second config) =
      (step second.program config).map (rightConfig first second) := by
  unfold step
  dsimp only [rightConfig,program]
  rw [sequence_right_code]
  cases instruction : second.code config.control <;>
    simp only [program,Instruction.relabel,rightConfig,Option.map_none,Option.map_some]
  split <;> simp only [Option.map_some,rightConfig]
  split <;> simp_all
theorem left_run {registers : Nat} (first second : Routine registers) (steps : Nat)
    {start finish : Config first.program} (success : Machine.run (step first.program) steps start = some finish) :
    Machine.run (step (sequence first second).program) steps (leftConfig first second start) =
      some (leftConfig first second finish) := by
  induction steps generalizing start with
  | zero => have equal := Option.some.inj success; subst finish; rfl
  | succ steps ih =>
      cases next : step first.program start with
      | none => simp only [Machine.run,next,Option.bind_none] at success; contradiction
      | some middle =>
          have tail : Machine.run (step first.program) steps middle = some finish := by
            simpa only [Machine.run,next,Option.bind_some] using success
          rw [Machine.run,left_step first second start middle next,Option.bind_some]
          exact ih tail
theorem right_run {registers : Nat} (first second : Routine registers) (steps : Nat) (start : Config second.program) :
    Machine.run (step (sequence first second).program) steps (rightConfig first second start) =
      (Machine.run (step second.program) steps start).map (rightConfig first second) :=
  (Machine.run_simulation _ _ _ (fun config => (right_step first second config).symm) steps start).symm
theorem sequence_run {registers : Nat} (first second : Routine registers)
    (firstSteps secondSteps : Nat) (store : Fin (registers+2) → List Bool)
    (middle : Config first.program) (last : Config second.program)
    (firstRun : Machine.run (step first.program) firstSteps ⟨0,store⟩ = some middle)
    (firstHalt : step first.program middle = none)
    (secondRun : Machine.run (step second.program) secondSteps ⟨0,middle.store⟩ = some last) :
    Machine.run (step (sequence first second).program) (firstSteps+1+secondSteps) ⟨0,store⟩ =
      some (rightConfig first second last) := by
  change Machine.run (step (sequence first second).program) _ (leftConfig first second ⟨0,store⟩) = _
  rw [show firstSteps+1+secondSteps = firstSteps+(secondSteps+1) by omega,Machine.run_add,
    left_run first second firstSteps firstRun,Option.bind_some,Machine.run,
    left_halt first second middle firstHalt,Option.bind_some,right_run,secondRun]
  rfl
end Routine
end Counting.StackMachine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
abbrev Store (registers : Nat) := Fin (registers+2) → List Bool
def loopControl {registers : Nat} (body : Routine registers) (control : Control body.program) :
    Fin (body.states+3) := ⟨control.val+2,by have bounded := control.isLt; change control.val < body.states+1 at bounded; omega⟩
def forEach {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers) : Routine registers where
  states := body.states+2
  code control :=
    if control.val = 0 then .pop counter 1 (loopControl body 0) (loopControl body 0)
    else if control.val = 1 then .halt
    else match body.code ⟨control.val-2,by have := control.isLt; omega⟩ with
      | .halt => .jump 0
      | instruction => instruction.relabel (loopControl body)
def loopConfig {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (config : Config body.program) : Config (forEach counter body).program :=
  ⟨loopControl body config.control,config.store⟩
theorem repeat_body_code {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (control : Control body.program) :
    (forEach counter body).code (loopControl body control) =
      match body.code control with
      | .halt => .jump 0
      | instruction => instruction.relabel (loopControl body) := by
  have notZero : ¬control.val+2 = 0 := by omega
  have notOne : ¬control.val+2 = 1 := by omega
  simp only [forEach,loopControl,notZero,notOne,if_false,Nat.add_sub_cancel]
  try rfl
theorem loop_step {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (config next : Config body.program) (success : step body.program config = some next) :
    step (forEach counter body).program (loopConfig counter body config) = some (loopConfig counter body next) := by
  unfold step at success ⊢
  dsimp only [loopConfig,program] at success ⊢
  rw [repeat_body_code]
  cases instruction : body.code config.control with
  | halt => simp [instruction] at success
  | jump target =>
      simp only [instruction,Option.some.injEq] at success
      subst next
      rfl
  | push register bit target =>
      simp only [instruction,Option.some.injEq] at success
      subst next
      rfl
  | pop register empty zero one =>
      cases contents : config.store register with
      | nil =>
          simp only [instruction,contents,Option.some.injEq] at success
          subst next
          simp only [Instruction.relabel,contents]
      | cons bit rest =>
          simp only [instruction,contents,Option.some.injEq] at success
          subst next
          cases bit <;> simp only [Instruction.relabel,contents,ite_true,Bool.false_eq_true,if_false]
theorem loop_halt {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (config : Config body.program) (halted : step body.program config = none) :
    step (forEach counter body).program (loopConfig counter body config) =
      some ⟨0,config.store⟩ := by
  have stop : body.code config.control = .halt := by
    cases instruction : body.code config.control <;> simp_all [step,program]
    split at halted <;> contradiction
  unfold step
  dsimp only [loopConfig,program]
  rw [repeat_body_code,stop]
theorem loop_run {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers) (steps : Nat)
    {start finish : Config body.program} (success : Machine.run (step body.program) steps start = some finish) :
    Machine.run (step (forEach counter body).program) steps (loopConfig counter body start) =
      some (loopConfig counter body finish) := by
  induction steps generalizing start with
  | zero => have equal := Option.some.inj success; subst finish; rfl
  | succ steps ih =>
      cases next : step body.program start with
      | none => simp only [Machine.run,next,Option.bind_none] at success; contradiction
      | some middle =>
          have tail : Machine.run (step body.program) steps middle = some finish := by
            simpa only [Machine.run,next,Option.bind_some] using success
          rw [Machine.run,loop_step counter body start middle next,Option.bind_some]
          exact ih tail
theorem repeat_empty {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (store : Store registers) (empty : store counter = []) :
    Machine.run (step (forEach counter body).program) 1 ⟨0,store⟩ = some ⟨1,store⟩ ∧
      step (forEach counter body).program ⟨1,store⟩ = none := by
  constructor
  · simp [Machine.run,step,program,forEach,empty]
    try rfl
  · simp [step,program,forEach]
theorem repeat_iteration {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (store : Store registers) (bit : Bool) (rest : List Bool) (contents : store counter = bit::rest)
    (steps : Nat) (finish : Config body.program)
    (executed : Machine.run (step body.program) steps ⟨0,Function.update store counter rest⟩ = some finish)
    (halted : step body.program finish = none) :
    Machine.run (step (forEach counter body).program) (steps+2) ⟨0,store⟩ = some ⟨0,finish.store⟩ := by
  have first : step (forEach counter body).program (⟨0,store⟩ : Config (forEach counter body).program) =
      some (loopConfig counter body ⟨0,Function.update store counter rest⟩) := by
    simp [step,program,forEach,contents,loopConfig]
  rw [show steps+2 = (steps+1)+1 by omega,Machine.run,first,Option.bind_some,
    Machine.run_add,loop_run counter body steps executed,Option.bind_some]
  rw [Machine.run,loop_halt counter body finish halted,Option.bind_some]
  rfl
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
def Executes {registers : Nat} (routine : Routine registers)
    (initial : Store registers) (steps : Nat) (result : Store registers) : Prop :=
  ∃ finish : Config routine.program,
    Machine.run (step routine.program) steps ⟨0,initial⟩ = some finish ∧
      step routine.program finish = none ∧ finish.store = result
theorem Executes.sequence {registers : Nat} {first second : Routine registers}
    {initial middle result : Store registers} {firstSteps secondSteps : Nat}
    (firstRun : Executes first initial firstSteps middle)
    (secondRun : Executes second middle secondSteps result) :
    Executes (sequence first second) initial (firstSteps+1+secondSteps) result := by
  obtain ⟨firstFinal,ranFirst,haltFirst,firstStore⟩ := firstRun
  obtain ⟨secondFinal,ranSecond,haltSecond,secondStore⟩ := secondRun
  refine ⟨rightConfig first second secondFinal,?_,?_,secondStore⟩
  · exact sequence_run first second firstSteps secondSteps initial firstFinal secondFinal
      ranFirst haltFirst (firstStore ▸ ranSecond)
  · rw [right_step,haltSecond]
    rfl
def consume {registers : Nat} (counter : Fin (registers+2)) (store : Store registers) : Store registers :=
  Function.update store counter (store counter).tail
def iteration {registers : Nat} (counter : Fin (registers+2))
    (body : Store registers → Store registers) (store : Store registers) : Store registers :=
  body (consume counter store)
def loopTime {registers : Nat} (counter : Fin (registers+2))
    (body : Store registers → Store registers) (cost : Store registers → Nat) : Nat → Store registers → Nat
  | 0, _ => 1
  | count+1, store => cost (consume counter store)+2+loopTime counter body cost count (iteration counter body store)
theorem forEach_executes {registers : Nat} (counter : Fin (registers+2)) (routine : Routine registers)
    (body : Store registers → Store registers) (cost : Store registers → Nat)
    (executes : ∀ store, Executes routine store (cost store) (body store))
    (preserves : ∀ store, body store counter = store counter)
    (count : Nat) (store : Store registers) (length : (store counter).length = count) :
    Executes (forEach counter routine) store (loopTime counter body cost count store)
      ((iteration counter body)^[count] store) := by
  induction count generalizing store with
  | zero =>
      have empty : store counter = [] := List.length_eq_zero_iff.mp length
      obtain ⟨ran,halted⟩ := repeat_empty counter routine store empty
      exact ⟨⟨1,store⟩,ran,halted,rfl⟩
  | succ count ih =>
      cases contents : store counter with
      | nil => simp only [contents,List.length_nil] at length; omega
      | cons bit rest =>
          obtain ⟨middle,bodyRun,bodyHalt,bodyStore⟩ := executes (consume counter store)
          have nextLength : ((iteration counter body store) counter).length = count := by
            simp only [iteration,preserves,consume,Function.update_self,contents,List.tail_cons]
            simp only [contents,List.length_cons] at length
            omega
          obtain ⟨finish,tailRun,tailHalt,tailStore⟩ := ih (iteration counter body store) nextLength
          have firstRun := repeat_iteration counter routine store bit rest contents
            (cost (consume counter store)) middle (by simpa only [consume,contents,List.tail_cons] using bodyRun) bodyHalt
          have changed : middle.store = iteration counter body store := bodyStore
          refine ⟨finish,?_,tailHalt,?_⟩
          · change Machine.run (step (forEach counter routine).program)
              ((cost (consume counter store)+2)+loopTime counter body cost count (iteration counter body store)) _ = _
            rw [Machine.run_add,firstRun,Option.bind_some,changed,tailRun]
          · rw [Function.iterate_succ_apply]
            exact tailStore
theorem loopTime_le {registers : Nat} (counter : Fin (registers+2))
    (body : Store registers → Store registers) (cost : Store registers → Nat)
    (invariant : Store registers → Prop) (bodyBound : Nat)
    (preserved : ∀ store, invariant store → invariant (iteration counter body store))
    (bounded : ∀ store, invariant store → cost (consume counter store) ≤ bodyBound)
    (count : Nat) (store : Store registers) (valid : invariant store) :
    loopTime counter body cost count store ≤ count*(bodyBound+2)+1 := by
  induction count generalizing store with
  | zero => simp only [loopTime,Nat.zero_mul,Nat.zero_add,le_refl]
  | succ count ih =>
      have next := ih (iteration counter body store) (preserved store valid)
      have current := bounded store valid
      simp only [loopTime]
      nlinarith
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
abbrev skip (registers : Nat) : Routine registers := ⟨0,fun _ => .halt⟩
variable {registers : Nat}
theorem skip_executes (store : Store registers) : Executes (skip registers) store 0 store :=
  ⟨⟨0,store⟩,rfl,rfl,rfl⟩
abbrev pushBit {registers : Nat} (target : Fin (registers+2)) (bit : Bool) : Routine registers :=
  ⟨1,fun control => if control = 0 then .push target bit 1 else .halt⟩
theorem pushBit_executes (target : Fin (registers+2)) (bit : Bool) (store : Store registers) :
    Executes (pushBit target bit) store 1 (Function.update store target (bit::store target)) := by
  refine ⟨⟨1,Function.update store target (bit::store target)⟩,?_,?_,rfl⟩
  · simp [Machine.run,step,pushBit]
  · simp [step,pushBit]
abbrev clear (target : Fin (registers+2)) : Routine registers :=
  ⟨1,fun control => if control = 0 then .pop target 1 0 0 else .halt⟩
theorem clear_executes (target : Fin (registers+2)) (store : Store registers) :
    Executes (clear target) store ((store target).length+1) (Function.update store target []) := by
  generalize content : store target = bits
  induction bits generalizing store with
  | nil =>
      have changed : Function.update store target [] = store := by rw [← content,Function.update_eq_self]
      refine ⟨⟨1,store⟩,?_,?_,changed.symm⟩
      · simp [Machine.run,step,clear,content]
      · simp [step,clear]
  | cons bit bits ih =>
      obtain ⟨finish,ran,halted,result⟩ := ih (Function.update store target bits) (by simp)
      refine ⟨finish,?_,halted,?_⟩
      · have first : step (clear target).program (⟨0,store⟩ : Config (clear target).program) =
            some ⟨0,Function.update store target bits⟩ := by simp [step,clear,content]
        rw [List.length_cons,Machine.run,first,Option.bind_some]
        exact ran
      · simpa only [Function.update_idem] using result
def prepend (target : Fin (registers+2)) : List Bool → Routine registers
  | [] => skip registers
  | bit::rest => sequence (prepend target rest) (pushBit target bit)
theorem prepend_executes (target : Fin (registers+2)) (word : List Bool) (store : Store registers) :
    Executes (prepend target word) store (2*word.length) (Function.update store target (word++store target)) := by
  induction word generalizing store with
  | nil => simpa only [prepend,List.length_nil,Nat.mul_zero,List.nil_append,Function.update_eq_self] using skip_executes store
  | cons bit rest ih =>
      have combined := (ih store).sequence (pushBit_executes target bit (Function.update store target (rest++store target)))
      simpa only [prepend,List.length_cons,List.cons_append,Function.update_self,Function.update_idem,
        show 2*(rest.length+1) = 2*rest.length+1+1 by omega] using combined
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
abbrev discardBit {registers : Nat} (target : Fin (registers+2)) : Routine registers :=
  ⟨1,fun control => if control = 0 then .pop target 1 1 1 else .halt⟩
variable {registers : Nat}
theorem discardBit_executes (target : Fin (registers+2)) (store : Store registers) :
    Executes (discardBit target) store 1 (Function.update store target (store target).tail) := by
  refine ⟨⟨1,Function.update store target (store target).tail⟩,?_,?_,rfl⟩
  · cases content : store target with
    | nil =>
        have same : Function.update store target [] = store := by rw [← content,Function.update_eq_self]
        simp [Machine.run,step,discardBit,content,same]
    | cons bit rest => cases bit <;> simp [Machine.run,step,discardBit,content]
  · simp [step,discardBit]
def discard (target : Fin (registers+2)) : Nat → Routine registers
  | 0 => skip registers
  | count+1 => sequence (discard target count) (discardBit target)
theorem discard_executes (target : Fin (registers+2)) (count : Nat) (store : Store registers) :
    Executes (discard target count) store (2*count) (Function.update store target ((store target).drop count)) := by
  induction count with
  | zero => simpa only [discard,Nat.mul_zero,List.drop_zero,Function.update_eq_self] using skip_executes store
  | succ count ih =>
      have combined := ih.sequence (discardBit_executes target (Function.update store target ((store target).drop count)))
      simpa only [discard,Function.update_self,Function.update_idem,List.tail_drop,
        show 2*(count+1)=2*count+1+1 by omega] using combined
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def branchYesControl {extra : Nat} (yes no : Routine extra) (control : Control yes.program) :
    Fin (yes.states+no.states+3) := ⟨1+control.val,by have := control.isLt; change control.val<yes.states+1 at this; omega⟩
def branchNoControl {extra : Nat} (yes no : Routine extra) (control : Control no.program) :
    Fin (yes.states+no.states+3) := ⟨yes.states+2+control.val,by have := control.isLt; change control.val<no.states+1 at this; omega⟩
def branchRoutine {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra) : Routine extra where
  states := yes.states+no.states+2
  code control :=
    if zero : control.val=0 then
      .pop flag (branchNoControl yes no 0) (branchNoControl yes no 0) (branchYesControl yes no 0)
    else if inside : control.val<yes.states+2 then
      (yes.code ⟨control.val-1,by omega⟩).relabel (branchYesControl yes no)
    else
      (no.code ⟨control.val-(yes.states+2),by have:=control.isLt; omega⟩).relabel (branchNoControl yes no)
def branchYesConfig {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (config : Config yes.program) : Config (branchRoutine flag yes no).program :=
  ⟨branchYesControl yes no config.control,config.store⟩
def branchNoConfig {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (config : Config no.program) : Config (branchRoutine flag yes no).program :=
  ⟨branchNoControl yes no config.control,config.store⟩
theorem branch_yes_code {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (control : Control yes.program) :
    (branchRoutine flag yes no).code (branchYesControl yes no control) =
      (yes.code control).relabel (branchYesControl yes no) := by
  have positive : 1+control.val≠0 := by omega
  have inside : 1+control.val<yes.states+2 := by have:=control.isLt; change control.val<yes.states+1 at this; omega
  simp only [branchRoutine,branchYesControl,dif_neg positive,dif_pos inside,Nat.add_sub_cancel_left]
theorem branch_no_code {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (control : Control no.program) :
    (branchRoutine flag yes no).code (branchNoControl yes no control) =
      (no.code control).relabel (branchNoControl yes no) := by
  have positive : yes.states+2+control.val≠0 := by omega
  have outside : ¬yes.states+2+control.val<yes.states+2 := by omega
  simp only [branchRoutine,branchNoControl,dif_neg positive,dif_neg outside,Nat.add_sub_cancel_left]
theorem branch_yes_step {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (config : Config yes.program) :
    step (branchRoutine flag yes no).program (branchYesConfig flag yes no config) =
      (step yes.program config).map (branchYesConfig flag yes no) := by
  unfold step
  dsimp only [branchYesConfig,Routine.program]
  rw [branch_yes_code]
  cases instruction : yes.code config.control <;>
    simp only [Instruction.relabel,branchYesConfig,Option.map_none,Option.map_some]
  try rfl
  split <;> simp only [Option.map_some,branchYesConfig]
  split <;> rfl
theorem branch_no_step {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (config : Config no.program) :
    step (branchRoutine flag yes no).program (branchNoConfig flag yes no config) =
      (step no.program config).map (branchNoConfig flag yes no) := by
  unfold step
  dsimp only [branchNoConfig,Routine.program]
  rw [branch_no_code]
  cases instruction : no.code config.control <;>
    simp only [Instruction.relabel,branchNoConfig,Option.map_none,Option.map_some]
  try rfl
  split <;> simp only [Option.map_some,branchNoConfig]
  split <;> rfl
theorem branch_yes_run {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (time : Nat) (config : Config yes.program) :
    Machine.run (step (branchRoutine flag yes no).program) time (branchYesConfig flag yes no config) =
      (Machine.run (step yes.program) time config).map (branchYesConfig flag yes no) :=
  (Machine.run_simulation _ _ _ (fun config => (branch_yes_step flag yes no config).symm) time config).symm
theorem branch_no_run {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (time : Nat) (config : Config no.program) :
    Machine.run (step (branchRoutine flag yes no).program) time (branchNoConfig flag yes no config) =
      (Machine.run (step no.program) time config).map (branchNoConfig flag yes no) :=
  (Machine.run_simulation _ _ _ (fun config => (branch_no_step flag yes no config).symm) time config).symm
theorem branch_executes_true {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (store result : Routine.Store extra) (tail : List Bool) (time : Nat)
    (condition : store flag=true::tail)
    (body : Routine.Executes yes (Function.update store flag tail) time result) :
    Routine.Executes (branchRoutine flag yes no) store (1+time) result := by
  obtain ⟨finish,executed,halted,output⟩:=body
  refine ⟨branchYesConfig flag yes no finish,?_,?_,output⟩
  · have first : Machine.run (step (branchRoutine flag yes no).program) 1 ⟨0,store⟩ =
        some (branchYesConfig flag yes no ⟨0,Function.update store flag tail⟩) := by
      simp [Machine.run,step,branchRoutine,condition,branchYesConfig]
    rw [Machine.run_add,first,Option.bind_some,branch_yes_run,executed]
    rfl
  · rw [branch_yes_step,halted]
    rfl
theorem branch_executes_false {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (store result : Routine.Store extra) (tail : List Bool) (time : Nat)
    (condition : store flag=false::tail)
    (body : Routine.Executes no (Function.update store flag tail) time result) :
    Routine.Executes (branchRoutine flag yes no) store (1+time) result := by
  obtain ⟨finish,executed,halted,output⟩:=body
  refine ⟨branchNoConfig flag yes no finish,?_,?_,output⟩
  · have first : Machine.run (step (branchRoutine flag yes no).program) 1 ⟨0,store⟩ =
        some (branchNoConfig flag yes no ⟨0,Function.update store flag tail⟩) := by
      simp [Machine.run,step,branchRoutine,condition,branchNoConfig]
    rw [Machine.run_add,first,Option.bind_some,branch_no_run,executed]
    rfl
  · rw [branch_no_step,halted]
    rfl
theorem branch_executes_empty {extra : Nat} (flag : Fin (extra+2)) (yes no : Routine extra)
    (store result : Routine.Store extra) (time : Nat)
    (condition : store flag=[])
    (body : Routine.Executes no store time result) :
    Routine.Executes (branchRoutine flag yes no) store (1+time) result := by
  obtain ⟨finish,executed,halted,output⟩:=body
  refine ⟨branchNoConfig flag yes no finish,?_,?_,output⟩
  · have first : Machine.run (step (branchRoutine flag yes no).program) 1 ⟨0,store⟩ =
        some (branchNoConfig flag yes no ⟨0,store⟩) := by
      simp [Machine.run,step,branchRoutine,condition,branchNoConfig]
    rw [Machine.run_add,first,Option.bind_some,branch_no_run,executed]
    rfl
  · rw [branch_no_step,halted]
    rfl
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.ListPrograms
def reverseProgram (extra : Nat) (source target : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 3
  code state := match state.val with
    | 0 => .pop source 3 1 2
    | 1 => .push target false 0
    | 2 => .push target true 0
    | _ => .halt
def reverseConfig (extra : Nat) (source target : Fin (extra+2))
    (state : Control (reverseProgram extra source target))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Config (reverseProgram extra source target) :=
  ⟨state, fun r => if r=source then input else if r=target then output else base r⟩
theorem reverse_bit (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (bit : Bool) (input output : List Bool) :
    Machine.run (step (reverseProgram extra source target)) 2
      (reverseConfig extra source target 0 base (bit::input) output) =
      some (reverseConfig extra source target 0 base input (bit::output)) := by
  cases bit <;>
    simp only [Machine.run, step, reverseProgram, reverseConfig]
  all_goals
    try simp [Ne.symm distinct]
    all_goals
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases a : r=source
      · subst r; simp [distinct]
      · by_cases b : r=target
        · subst r; simp [Ne.symm distinct]
        · simp [a, b]
theorem reverse_empty (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (output : List Bool) :
    step (reverseProgram extra source target) (reverseConfig extra source target 0 base [] output) =
      some (reverseConfig extra source target 3 base [] output) := by
  simp [step, reverseProgram, reverseConfig]
  try rfl
theorem reverse_run (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Machine.run (step (reverseProgram extra source target)) (2*input.length+1)
      (reverseConfig extra source target 0 base input output) =
      some (reverseConfig extra source target 3 base [] (input.reverse++output)) := by
  induction input generalizing output with
  | nil =>
      rw [show 2*([].length)+1=1 by rfl, Machine.run, reverse_empty, Option.bind_some]
      rfl
  | cons bit input ih =>
      rw [List.length_cons, show 2*(input.length+1)+1=2+(2*input.length+1) by omega,
        Machine.run_add, reverse_bit extra source target distinct, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem reverse_halted (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    step (reverseProgram extra source target) (reverseConfig extra source target 3 base input output) = none := rfl
theorem reverse_computes : ComputesIn (reverseProgram 0 0 1) List.reverse (fun length => 2*length+1) := by
  intro input
  let base : Fin 2 → List Bool := fun _ => []
  refine ⟨2*input.length+1, reverseConfig 0 0 1 3 base [] input.reverse, le_rfl, ⟨?_, reverse_halted _ _ _ _ _ _⟩, rfl⟩
  have start : initial (reverseProgram 0 0 1) input = reverseConfig 0 0 1 0 base input [] := by
    apply congrArg (Config.mk _)
    funext r
    fin_cases r <;> rfl
  rw [start]
  simpa only [List.append_nil] using reverse_run 0 0 1 (by decide) base input []
def copyProgram (extra : Nat) (source target temporary : Fin (extra+3)) : Program where
  extraRegisters := extra+1
  states := 8
  code state := match state.val with
    | 0 => .pop source 3 1 2
    | 1 => .push temporary false 0
    | 2 => .push temporary true 0
    | 3 => .pop temporary 8 4 5
    | 4 => .push source false 6
    | 5 => .push source true 7
    | 6 => .push target false 3
    | 7 => .push target true 3
    | _ => .halt
def copyConfig (extra : Nat) (source target temporary : Fin (extra+3))
    (state : Control (copyProgram extra source target temporary))
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    Config (copyProgram extra source target temporary) :=
  ⟨state, fun r => if r=source then input else if r=target then output else if r=temporary then work else base r⟩
theorem copy_prepare_bit (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (bit : Bool) (input output work : List Bool) :
    Machine.run (step (copyProgram extra source target temporary)) 2
      (copyConfig extra source target temporary 0 base (bit::input) output work) =
      some (copyConfig extra source target temporary 0 base input output (bit::work)) := by
  cases bit <;> simp only [Machine.run, step, copyProgram, copyConfig]
  all_goals
    simp [Ne.symm sw, Ne.symm tw]
    all_goals
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases a : r=source
      · subst r; simp [sw]
      · by_cases b : r=target
        · subst r; simp [Ne.symm st, tw]
        · by_cases c : r=temporary
          · subst r; simp [Ne.symm sw, Ne.symm tw]
          · simp [a, b, c]
theorem copy_prepare_empty (extra : Nat) (source target temporary : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (output work : List Bool) :
    step (copyProgram extra source target temporary)
      (copyConfig extra source target temporary 0 base [] output work) =
      some (copyConfig extra source target temporary 3 base [] output work) := by
  simp [step, copyProgram, copyConfig]
  try rfl
theorem copy_prepare_run (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    Machine.run (step (copyProgram extra source target temporary)) (2*input.length+1)
      (copyConfig extra source target temporary 0 base input output work) =
      some (copyConfig extra source target temporary 3 base [] output (input.reverse++work)) := by
  induction input generalizing work with
  | nil =>
      rw [show 2*([].length)+1=1 by rfl, Machine.run, copy_prepare_empty, Option.bind_some]
      rfl
  | cons bit input ih =>
      rw [List.length_cons, show 2*(input.length+1)+1=2+(2*input.length+1) by omega,
        Machine.run_add, copy_prepare_bit extra source target temporary st sw tw, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem copy_restore_bit (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (bit : Bool) (input output work : List Bool) :
    Machine.run (step (copyProgram extra source target temporary)) 3
      (copyConfig extra source target temporary 3 base input output (bit::work)) =
      some (copyConfig extra source target temporary 3 base (bit::input) (bit::output) work) := by
  cases bit <;> dsimp [Machine.run, step, copyProgram, copyConfig]
  all_goals
    simp [Ne.symm st, Ne.symm sw, Ne.symm tw, sw, tw]
    all_goals
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases a : r=source
      · subst r; simp [st]
      · by_cases b : r=target
        · subst r; simp [Ne.symm st]
        · by_cases c : r=temporary
          · subst r; simp [Ne.symm sw, Ne.symm tw]
          · simp [a, b, c]
theorem copy_restore_empty (extra : Nat) (source target temporary : Fin (extra+3))
    (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output : List Bool) :
    step (copyProgram extra source target temporary)
      (copyConfig extra source target temporary 3 base input output []) =
      some (copyConfig extra source target temporary 8 base input output []) := by
  simp [step, copyProgram, copyConfig, Ne.symm sw, Ne.symm tw]
  try rfl
theorem copy_restore_run (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    Machine.run (step (copyProgram extra source target temporary)) (3*work.length+1)
      (copyConfig extra source target temporary 3 base input output work) =
      some (copyConfig extra source target temporary 8 base (work.reverse++input) (work.reverse++output) []) := by
  induction work generalizing input output with
  | nil =>
      rw [show 3*([].length)+1=1 by rfl, Machine.run, copy_restore_empty _ _ _ _ sw tw, Option.bind_some]
      rfl
  | cons bit work ih =>
      rw [List.length_cons, show 3*(work.length+1)+1=3+(3*work.length+1) by omega,
        Machine.run_add, copy_restore_bit extra source target temporary st sw tw, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem copy_run (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output : List Bool) :
    Machine.run (step (copyProgram extra source target temporary)) (5*input.length+2)
      (copyConfig extra source target temporary 0 base input output []) =
      some (copyConfig extra source target temporary 8 base input (input++output) []) := by
  rw [show 5*input.length+2=(2*input.length+1)+(3*input.length+1) by omega,
    Machine.run_add, copy_prepare_run extra source target temporary st sw tw,
    Option.bind_some, List.append_nil, ← List.length_reverse (as := input),
    copy_restore_run extra source target temporary st sw tw,
    List.reverse_reverse, List.append_nil]
theorem copy_halted (extra : Nat) (source target temporary : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    step (copyProgram extra source target temporary)
      (copyConfig extra source target temporary 8 base input output work) = none := rfl
theorem copy_computes : ComputesIn (copyProgram 0 0 1 2) id (fun length => 5*length+2) := by
  intro input
  let base : Fin 3 → List Bool := fun _ => []
  refine ⟨5*input.length+2, copyConfig 0 0 1 2 8 base input input [], le_rfl,
    ⟨?_, copy_halted _ _ _ _ _ _ _ _⟩, rfl⟩
  have start : initial (copyProgram 0 0 1 2) input = copyConfig 0 0 1 2 0 base input [] [] := by
    apply congrArg (Config.mk _)
    funext r
    fin_cases r <;> rfl
  rw [start]
  simpa only [List.append_nil] using copy_run 0 0 1 2 (by decide) (by decide) (by decide) base input []
end Counting.StackMachine.ListPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Unary
def lengthProgram (extra : Nat) (source target temporary : Fin (extra+3)) : Program where
  extraRegisters := extra+1
  states := 8
  code state := match state.val with
    | 0 => .pop source 3 1 2
    | 1 => .push temporary false 0
    | 2 => .push temporary true 0
    | 3 => .pop temporary 8 4 5
    | 4 => .push source false 6
    | 5 => .push source true 7
    | 6 => .push target true 3
    | 7 => .push target true 3
    | _ => .halt
def lengthConfig (extra : Nat) (source target temporary : Fin (extra+3))
    (state : Control (lengthProgram extra source target temporary))
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    Config (lengthProgram extra source target temporary) :=
  ⟨state, fun r => if r=source then input else if r=target then output else if r=temporary then work else base r⟩
theorem length_prepare_bit (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (bit : Bool) (input output work : List Bool) :
    Machine.run (step (lengthProgram extra source target temporary)) 2
      (lengthConfig extra source target temporary 0 base (bit::input) output work) =
      some (lengthConfig extra source target temporary 0 base input output (bit::work)) := by
  cases bit <;> simp only [Machine.run, step, lengthProgram, lengthConfig]
  all_goals
    simp [Ne.symm sw, Ne.symm tw]
    try refine ⟨rfl, ?_⟩
    try funext r
    by_cases a : r=source
    · subst r; simp [sw]
    · by_cases b : r=target
      · subst r; simp [Ne.symm st, tw]
      · by_cases c : r=temporary
        · subst r; simp [Ne.symm sw, Ne.symm tw]
        · simp [a, b, c]
theorem length_prepare_empty (extra : Nat) (source target temporary : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (output work : List Bool) :
    step (lengthProgram extra source target temporary)
      (lengthConfig extra source target temporary 0 base [] output work) =
      some (lengthConfig extra source target temporary 3 base [] output work) := by
  simp [step, lengthProgram, lengthConfig]
  try rfl
theorem length_prepare_run (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    Machine.run (step (lengthProgram extra source target temporary)) (2*input.length+1)
      (lengthConfig extra source target temporary 0 base input output work) =
      some (lengthConfig extra source target temporary 3 base [] output (input.reverse++work)) := by
  induction input generalizing work with
  | nil =>
      rw [show 2*([].length)+1=1 by rfl, Machine.run, length_prepare_empty, Option.bind_some]
      rfl
  | cons bit input ih =>
      rw [List.length_cons, show 2*(input.length+1)+1=2+(2*input.length+1) by omega,
        Machine.run_add, length_prepare_bit extra source target temporary st sw tw, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem length_restore_bit (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (bit : Bool) (input output work : List Bool) :
    Machine.run (step (lengthProgram extra source target temporary)) 3
      (lengthConfig extra source target temporary 3 base input output (bit::work)) =
      some (lengthConfig extra source target temporary 3 base (bit::input) (true::output) work) := by
  cases bit <;> dsimp [Machine.run, step, lengthProgram, lengthConfig]
  all_goals
    simp [Ne.symm st, Ne.symm sw, Ne.symm tw, sw, tw]
    try refine ⟨rfl, ?_⟩
    try funext r
    by_cases a : r=source
    · subst r; simp [st]
    · by_cases b : r=target
      · subst r; simp [Ne.symm st]
      · by_cases c : r=temporary
        · subst r; simp [Ne.symm sw, Ne.symm tw]
        · simp [a, b, c]
theorem length_restore_empty (extra : Nat) (source target temporary : Fin (extra+3))
    (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output : List Bool) :
    step (lengthProgram extra source target temporary)
      (lengthConfig extra source target temporary 3 base input output []) =
      some (lengthConfig extra source target temporary 8 base input output []) := by
  simp [step, lengthProgram, lengthConfig, Ne.symm sw, Ne.symm tw]
  try rfl
theorem length_restore_run (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    Machine.run (step (lengthProgram extra source target temporary)) (3*work.length+1)
      (lengthConfig extra source target temporary 3 base input output work) =
      some (lengthConfig extra source target temporary 8 base (work.reverse++input) (List.replicate work.length true++output) []) := by
  induction work generalizing input output with
  | nil =>
      rw [show 3*([].length)+1=1 by rfl, Machine.run, length_restore_empty _ _ _ _ sw tw, Option.bind_some]
      rfl
  | cons bit work ih =>
      rw [List.length_cons, show 3*(work.length+1)+1=3+(3*work.length+1) by omega,
        Machine.run_add, length_restore_bit extra source target temporary st sw tw, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.replicate_succ']
theorem length_run (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output : List Bool) :
    Machine.run (step (lengthProgram extra source target temporary)) (5*input.length+2)
      (lengthConfig extra source target temporary 0 base input output []) =
      some (lengthConfig extra source target temporary 8 base input (List.replicate input.length true++output) []) := by
  rw [show 5*input.length+2=(2*input.length+1)+(3*input.length+1) by omega,
    Machine.run_add, length_prepare_run extra source target temporary st sw tw,
    Option.bind_some, List.append_nil, ← List.length_reverse (as := input),
    length_restore_run extra source target temporary st sw tw,
    List.reverse_reverse, List.append_nil, List.length_reverse]
theorem length_halted (extra : Nat) (source target temporary : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    step (lengthProgram extra source target temporary)
      (lengthConfig extra source target temporary 8 base input output work) = none := rfl
theorem length_computes : ComputesIn (lengthProgram 0 0 1 2)
    (fun input => List.replicate input.length true) (fun length => 5*length+2) := by
  intro input
  let base : Fin 3 → List Bool := fun _ => []
  refine ⟨5*input.length+2,
    lengthConfig 0 0 1 2 8 base input (List.replicate input.length true) [], le_rfl,
    ⟨?_, length_halted _ _ _ _ _ _ _ _⟩, rfl⟩
  have start : initial (lengthProgram 0 0 1 2) input = lengthConfig 0 0 1 2 0 base input [] [] := by
    apply congrArg (Config.mk _)
    funext r
    fin_cases r <;> rfl
  rw [start]
  simpa only [List.append_nil] using
    length_run 0 0 1 2 (by decide) (by decide) (by decide) base input []
end Counting.StackMachine.Unary
end
section
namespace Counting.Machine
def increment : List Bool → List Bool
  | [] => [true]
  | false :: tail => true :: tail
  | true :: tail => false :: increment tail
def carryLength : List Bool → Nat
  | true :: tail => carryLength tail + 1
  | _ => 0
def carrySuffix : List Bool → List Bool
  | true :: tail => carrySuffix tail
  | false :: tail => tail
  | [] => []
theorem increment_eq (bits : List Bool) :
    increment bits = List.replicate (carryLength bits) false ++ true :: carrySuffix bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => cases bit <;> simp [increment, carryLength, carrySuffix, ih, List.replicate_succ]
theorem increment_value (bits : List Bool) : Encoding.value (increment bits) = Encoding.value bits + 1 := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      cases bit <;> simp only [increment, Encoding.value, Nat.bit_val, Bool.toNat_false,
        Bool.toNat_true] at *
      omega
theorem increment_bits (n : Nat) : increment n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit bit n admissible ih =>
      rw [Nat.bits_append_bit n bit admissible]
      cases bit with
      | false => simpa only [increment, Nat.bit_false] using (Nat.bit1_bits n).symm
      | true =>
          rw [increment, ih]
          have arithmetic : Nat.bit true n + 1 = 2 * (n + 1) := by simp [Nat.bit_val]; omega
          rw [arithmetic, Nat.bit0_bits (n + 1) (by omega)]
theorem carryLength_le (bits : List Bool) : carryLength bits ≤ bits.length := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => cases bit <;> simp only [carryLength, List.length_cons] <;> omega
def incrementProgram : Program where
  states := 3
  code state symbol :=
    match state.val, symbol with
    | 0, .one => some (1, .write .zero)
    | 0, .zero | 0, .blank => some (2, .write .one)
    | 1, _ => some (0, .move .right)
    | 2, .zero | 2, .one => some (2, .move .left)
    | 2, .blank => some (3, .move .right)
    | _, _ => none
  accept state := state == 3
def carryStart (left : List Symbol) (bits : List Bool) : Config incrementProgram :=
  ⟨0, ⟨left, (bits.map bitSymbol).headD .blank, (bits.map bitSymbol).tail⟩⟩
def carryEnd (left : List Symbol) (bits : List Bool) : Config incrementProgram :=
  ⟨2, ⟨List.replicate (carryLength bits) .zero ++ left, .one, (carrySuffix bits).map bitSymbol⟩⟩
theorem carry_run (left : List Symbol) (bits : List Bool) :
    run (step incrementProgram) (2 * carryLength bits + 1) (carryStart left bits) =
      some (carryEnd left bits) := by
  induction bits generalizing left with
  | nil => rfl
  | cons bit bits ih =>
      cases bit with
      | false => rfl
      | true =>
          rw [show 2 * carryLength (true :: bits) + 1 = 2 + (2 * carryLength bits + 1) by
            simp only [carryLength]; omega, run_add]
          have first : run (step incrementProgram) 2 (carryStart left (true :: bits)) =
              some (carryStart (.zero :: left) bits) := by rfl
          rw [first, Option.bind_some, ih]
          simp only [carryEnd, carryLength, carrySuffix, List.replicate_succ', List.append_assoc,
            List.singleton_append]
def rewindStart (left : List Bool) (head : Bool) (right : List Symbol) : Config incrementProgram :=
  ⟨2, ⟨left.map bitSymbol, bitSymbol head, right⟩⟩
def rewindEnd (word : List Symbol) : Config incrementProgram :=
  ⟨3, ⟨[.blank], word.headD .blank, word.tail⟩⟩
theorem rewind_run (left : List Bool) (head : Bool) (right : List Symbol) :
    run (step incrementProgram) (left.length + 2) (rewindStart left head right) =
      some (rewindEnd (left.reverse.map bitSymbol ++ bitSymbol head :: right)) := by
  induction left generalizing head right with
  | nil => cases head <;> rfl
  | cons bit tail ih =>
      rw [show (bit :: tail).length + 2 = (tail.length + 2) + 1 by simp only [List.length_cons]]
      have first : step incrementProgram (rewindStart (bit :: tail) head right) =
          some (rewindStart tail bit (bitSymbol head :: right)) := by cases head <;> rfl
      rw [run, first, Option.bind_some, ih]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
theorem increment_run (bits : List Bool) :
    run (step incrementProgram) (3 * carryLength bits + 3) (initial incrementProgram bits) =
      some (rewindEnd ((increment bits).map bitSymbol)) := by
  rw [show 3 * carryLength bits + 3 = (2 * carryLength bits + 1) + (carryLength bits + 2) by omega,
    run_add]
  change (run (step incrementProgram) (2 * carryLength bits + 1) (carryStart [] bits)).bind _ = _
  rw [carry_run, Option.bind_some]
  have carry : carryEnd [] bits = rewindStart (List.replicate (carryLength bits) false) true
      ((carrySuffix bits).map bitSymbol) := by
    simp only [carryEnd, rewindStart, List.map_replicate, bitSymbol, Bool.false_eq_true,
      if_false, if_true, List.append_nil]
  rw [carry]
  simpa only [List.length_replicate, List.reverse_replicate, List.map_replicate, increment_eq,
    List.map_append, List.map_cons] using
    rewind_run (List.replicate (carryLength bits) false) true ((carrySuffix bits).map bitSymbol)
theorem increment_halts (bits : List Bool) :
    HaltsAt incrementProgram bits (3 * carryLength bits + 3)
      (rewindEnd ((increment bits).map bitSymbol)) := by
  exact ⟨increment_run bits, rfl⟩
theorem increment_steps_le (bits : List Bool) : 3 * carryLength bits + 3 ≤ 3 * bits.length + 3 := by
  have := carryLength_le bits
  omega
theorem increment_output (bits : List Bool) :
    (rewindEnd ((increment bits).map bitSymbol)).tape.denotes.right₀ =
      Turing.ListBlank.mk ((increment bits).map bitSymbol) := by
  have nonempty : increment bits ≠ [] := by rw [increment_eq]; simp
  cases equal : (increment bits).map bitSymbol with
  | nil => simp only [List.map_eq_nil_iff] at equal; exact (nonempty equal).elim
  | cons head tail => rfl
theorem increment_binary_correct (n : Nat) :
    ∃ steps output, steps ≤ 3 * n.size + 3 ∧ HaltsAt incrementProgram n.bits steps output ∧
      output.tape.denotes.right₀ = Turing.ListBlank.mk ((increment n.bits).map bitSymbol) ∧
      Encoding.value (increment n.bits) = n + 1 := by
  refine ⟨_, _, ?_, increment_halts n.bits, increment_output n.bits, ?_⟩
  · simpa only [Encoding.bits_length] using increment_steps_le n.bits
  · rw [increment_value, Encoding.value_bits]
end Counting.Machine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Unary
def toBinaryProgram (extra : Nat) (counter accumulator scratch : Fin (extra+3)) : Program where
  extraRegisters := extra+1
  states := 6
  code state := match state.val with
    | 0 => .pop counter 6 1 1
    | 1 => .pop accumulator 3 3 2
    | 2 => .push scratch false 1
    | 3 => .push accumulator true 4
    | 4 => .pop scratch 0 5 5
    | 5 => .push accumulator false 4
    | _ => .halt
def binaryConfig (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (state : Control (toBinaryProgram extra counter accumulator scratch))
    (base : Fin (extra+3) → List Bool) (unary binary work : List Bool) :
    Config (toBinaryProgram extra counter accumulator scratch) :=
  ⟨state, fun r => if r=counter then unary else if r=accumulator then binary else if r=scratch then work else base r⟩
theorem restore_bit (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter ≠ accumulator) (cs : counter ≠ scratch) (as : accumulator ≠ scratch)
    (base : Fin (extra+3) → List Bool) (bit : Bool) (unary binary work : List Bool) :
    Machine.run (step (toBinaryProgram extra counter accumulator scratch)) 2
      (binaryConfig extra counter accumulator scratch 4 base unary binary (bit::work)) =
      some (binaryConfig extra counter accumulator scratch 4 base unary (false::binary) work) := by
  have ac := Ne.symm ca
  have sc := Ne.symm cs
  have sa := Ne.symm as
  cases bit <;> dsimp [Machine.run, step, toBinaryProgram, binaryConfig]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=counter
    · subst r; simp_all
    · by_cases b : r=accumulator
      · subst r; simp_all
      · by_cases c : r=scratch
        · subst r; simp_all
        · simp_all
theorem restore_empty (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (cs : counter ≠ scratch) (as : accumulator ≠ scratch)
    (base : Fin (extra+3) → List Bool) (unary binary : List Bool) :
    step (toBinaryProgram extra counter accumulator scratch)
      (binaryConfig extra counter accumulator scratch 4 base unary binary []) =
      some (binaryConfig extra counter accumulator scratch 0 base unary binary []) := by
  have sc := Ne.symm cs
  have sa := Ne.symm as
  dsimp [step, toBinaryProgram, binaryConfig]
  simp_all
  try rfl
theorem restore_run (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter ≠ accumulator) (cs : counter ≠ scratch) (as : accumulator ≠ scratch)
    (base : Fin (extra+3) → List Bool) (unary binary work : List Bool) :
    Machine.run (step (toBinaryProgram extra counter accumulator scratch)) (2*work.length+1)
      (binaryConfig extra counter accumulator scratch 4 base unary binary work) =
      some (binaryConfig extra counter accumulator scratch 0 base unary (List.replicate work.length false++binary) []) := by
  induction work generalizing binary with
  | nil =>
      rw [show 2*([].length)+1=1 by rfl, Machine.run, restore_empty _ _ _ _ cs as, Option.bind_some]
      rfl
  | cons bit work ih =>
      rw [List.length_cons, show 2*(work.length+1)+1=2+(2*work.length+1) by omega,
        Machine.run_add, restore_bit extra counter accumulator scratch ca cs as, Option.bind_some, ih]
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
theorem carry_one (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter ≠ accumulator) (cs : counter ≠ scratch) (as : accumulator ≠ scratch)
    (base : Fin (extra+3) → List Bool) (unary binary work : List Bool) :
    Machine.run (step (toBinaryProgram extra counter accumulator scratch)) 2
      (binaryConfig extra counter accumulator scratch 1 base unary (true::binary) work) =
      some (binaryConfig extra counter accumulator scratch 1 base unary binary (false::work)) := by
  have sc := Ne.symm cs
  have sa := Ne.symm as
  have ac := Ne.symm ca
  dsimp [Machine.run, step, toBinaryProgram, binaryConfig]
  simp_all
  try refine ⟨rfl, ?_⟩
  funext r
  by_cases a : r=counter
  · subst r; simp_all
  · by_cases b : r=accumulator
    · subst r; simp_all
    · by_cases c : r=scratch
      · subst r; simp_all
      · simp_all
theorem carry_zero (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter ≠ accumulator)
    (base : Fin (extra+3) → List Bool) (unary binary work : List Bool) :
    Machine.run (step (toBinaryProgram extra counter accumulator scratch)) 2
      (binaryConfig extra counter accumulator scratch 1 base unary (false::binary) work) =
      some (binaryConfig extra counter accumulator scratch 4 base unary (true::binary) work) := by
  have ac := Ne.symm ca
  dsimp [Machine.run, step, toBinaryProgram, binaryConfig]
  simp_all
  try refine ⟨rfl, ?_⟩
  funext r
  by_cases a : r=counter
  · subst r; simp_all
  · by_cases b : r=accumulator
    · subst r; simp_all
    · simp_all
theorem carry_empty (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter ≠ accumulator)
    (base : Fin (extra+3) → List Bool) (unary work : List Bool) :
    Machine.run (step (toBinaryProgram extra counter accumulator scratch)) 2
      (binaryConfig extra counter accumulator scratch 1 base unary [] work) =
      some (binaryConfig extra counter accumulator scratch 4 base unary [true] work) := by
  have ac := Ne.symm ca
  dsimp [Machine.run, step, toBinaryProgram, binaryConfig]
  simp_all
  try refine ⟨rfl, ?_⟩
  funext r
  by_cases a : r=counter
  · subst r; simp_all
  · by_cases b : r=accumulator
    · subst r; simp_all
    · simp_all
theorem increment_run (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter ≠ accumulator) (cs : counter ≠ scratch) (as : accumulator ≠ scratch)
    (base : Fin (extra+3) → List Bool) (unary binary work : List Bool) :
    Machine.run (step (toBinaryProgram extra counter accumulator scratch))
      (4*Machine.carryLength binary+2*work.length+3)
      (binaryConfig extra counter accumulator scratch 1 base unary binary work) =
      some (binaryConfig extra counter accumulator scratch 0 base unary
        (List.replicate work.length false++Machine.increment binary) []) := by
  induction binary generalizing work with
  | nil =>
      rw [show 4*Machine.carryLength []+2*work.length+3=2+(2*work.length+1) by simp only [Machine.carryLength]; omega,
        Machine.run_add, carry_empty _ _ _ _ ca, Option.bind_some,
        restore_run _ _ _ _ ca cs as]
      rfl
  | cons bit binary ih =>
      cases bit with
      | false =>
          rw [show 4*Machine.carryLength (false::binary)+2*work.length+3=2+(2*work.length+1) by simp only [Machine.carryLength]; omega,
            Machine.run_add, carry_zero _ _ _ _ ca, Option.bind_some,
            restore_run _ _ _ _ ca cs as]
          rfl
      | true =>
          have time : 4*Machine.carryLength (true::binary)+2*work.length+3 =
              2+(4*Machine.carryLength binary+2*(false::work).length+3) := by
            simp only [Machine.carryLength, List.length_cons]
            omega
          rw [time, Machine.run_add, carry_one _ _ _ _ ca cs as, Option.bind_some, ih]
          simp only [List.length_cons, List.replicate_succ', List.append_assoc,
            List.singleton_append, Machine.increment]
theorem consume_bit (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (bit : Bool) (unary binary work : List Bool) :
    step (toBinaryProgram extra counter accumulator scratch)
      (binaryConfig extra counter accumulator scratch 0 base (bit::unary) binary work) =
      some (binaryConfig extra counter accumulator scratch 1 base unary binary work) := by
  cases bit <;> dsimp [step, toBinaryProgram, binaryConfig] <;> simp
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=counter
    · subst r; simp
    · simp [a]
theorem consume_empty (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (binary work : List Bool) :
    step (toBinaryProgram extra counter accumulator scratch)
      (binaryConfig extra counter accumulator scratch 0 base [] binary work) =
      some (binaryConfig extra counter accumulator scratch 6 base [] binary work) := by
  dsimp [step, toBinaryProgram, binaryConfig]
  simp
  try rfl
theorem toBinary_run (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter ≠ accumulator) (cs : counter ≠ scratch) (as : accumulator ≠ scratch)
    (base : Fin (extra+3) → List Bool) (unary : List Bool) (initial : Nat) :
    ∃ transitions ≤ 4*unary.length*(initial+unary.length+1)+1,
      Machine.run (step (toBinaryProgram extra counter accumulator scratch)) transitions
        (binaryConfig extra counter accumulator scratch 0 base unary initial.bits []) =
        some (binaryConfig extra counter accumulator scratch 6 base [] (initial+unary.length).bits []) := by
  induction unary generalizing initial with
  | nil =>
      refine ⟨1, by simp, ?_⟩
      rw [Machine.run, consume_empty, Option.bind_some]
      rfl
  | cons bit unary ih =>
      obtain ⟨transitions, bounded, executed⟩ := ih (initial+1)
      have carryBound : Machine.carryLength initial.bits ≤ initial :=
        (Machine.carryLength_le initial.bits).trans (by rw [Encoding.bits_length]; exact Nat.size_le.mpr Nat.lt_two_pow_self)
      refine ⟨1+((4*Machine.carryLength initial.bits+3)+transitions), ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · rw [Nat.one_add, Machine.run, consume_bit, Option.bind_some, Machine.run_add]
        have increment := increment_run extra counter accumulator scratch ca cs as base unary initial.bits []
        simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.replicate_zero,
          List.nil_append, Machine.increment_bits] at increment
        rw [increment, Option.bind_some, executed]
        have total : initial+1+unary.length=initial+(bit::unary).length := by simp; omega
        rw [total]
theorem toBinary_halted (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (unary binary work : List Bool) :
    step (toBinaryProgram extra counter accumulator scratch)
      (binaryConfig extra counter accumulator scratch 6 base unary binary work) = none := rfl
theorem toBinary_computes : ComputesIn (toBinaryProgram 0 0 1 2)
    (fun input => input.length.bits) (fun length => 4*length*(length+1)+1) := by
  intro input
  let base : Fin 3 → List Bool := fun _ => []
  obtain ⟨transitions, bounded, executed⟩ :=
    toBinary_run 0 0 1 2 (by decide) (by decide) (by decide) base input 0
  refine ⟨transitions, binaryConfig 0 0 1 2 6 base [] input.length.bits [], ?_,
    ⟨?_, toBinary_halted _ _ _ _ _ _ _ _⟩, rfl⟩
  · simpa only [Nat.zero_add] using bounded
  · have start : StackMachine.initial (toBinaryProgram 0 0 1 2) input =
        binaryConfig 0 0 1 2 0 base input [] [] := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> rfl
    rw [start]
    simpa only [Nat.zero_add, Nat.zero_bits] using executed
end Counting.StackMachine.Unary
end
section
namespace Counting.StackMachine.DagValidation
open Routine
set_option backward.isDefEq.respectTransparency false
def incrementRoutine (extra : Nat) (counter accumulator scratch : Fin (extra+3)) : Routine (extra+1) :=
  sequence (pushBit counter true) (ofProgram (Unary.toBinaryProgram extra counter accumulator scratch))
theorem increment_executes (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter≠accumulator) (cs : counter≠scratch) (as : accumulator≠scratch)
    (store : Fin (extra+3)→List Bool) (counterEmpty : store counter=[]) (scratchEmpty : store scratch=[]) :
    Executes (incrementRoutine extra counter accumulator scratch) store
      (4*Machine.carryLength (store accumulator)+7)
      (Function.update store accumulator (Machine.increment (store accumulator))) := by
  have pushing:=pushBit_executes (registers := extra+1) counter true store
  rw [counterEmpty] at pushing
  have increment:=Unary.increment_run extra counter accumulator scratch ca cs as store [] (store accumulator) []
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.replicate_zero,List.nil_append] at increment
  have cycle : Machine.run (step (Unary.toBinaryProgram extra counter accumulator scratch))
      (4*Machine.carryLength (store accumulator)+5)
      (Unary.binaryConfig extra counter accumulator scratch 0 store [true] (store accumulator) [])=
      some (Unary.binaryConfig extra counter accumulator scratch 6 store []
        (Machine.increment (store accumulator)) []) := by
    have first : Machine.run (step (Unary.toBinaryProgram extra counter accumulator scratch)) 1
        (Unary.binaryConfig extra counter accumulator scratch 0 store [true] (store accumulator) [])=
        some (Unary.binaryConfig extra counter accumulator scratch 1 store [] (store accumulator) []) := by
      rw [Machine.run,Unary.consume_bit,Option.bind_some]
      rfl
    have last : Machine.run (step (Unary.toBinaryProgram extra counter accumulator scratch)) 1
        (Unary.binaryConfig extra counter accumulator scratch 0 store [] (Machine.increment (store accumulator)) [])=
        some (Unary.binaryConfig extra counter accumulator scratch 6 store [] (Machine.increment (store accumulator)) []) := by
      rw [Machine.run,Unary.consume_empty,Option.bind_some]
      rfl
    have total : 4*Machine.carryLength (store accumulator)+5=
        (1+(4*Machine.carryLength (store accumulator)+3))+1 := by omega
    rw [total,Machine.run_add]
    rw [Machine.run_add,first,Option.bind_some,increment,Option.bind_some,last]
  have initial : Unary.binaryConfig extra counter accumulator scratch 0 store [true] (store accumulator) []=
      (⟨0,Function.update store counter [true]⟩ : Config (Unary.toBinaryProgram extra counter accumulator scratch)) := by
    apply congrArg (Config.mk _)
    funext r
    by_cases c : r=counter
    · subst r;simp
    · by_cases a : r=accumulator
      · subst r;simp [Ne.symm ca]
      · by_cases s : r=scratch
        · subst r;simp [Ne.symm cs,Ne.symm as,scratchEmpty]
        · simp [c,a,s]
  have result : (Unary.binaryConfig extra counter accumulator scratch 6 store []
      (Machine.increment (store accumulator)) []).store=
      Function.update store accumulator (Machine.increment (store accumulator)) := by
    funext r
    by_cases c : r=counter
    · subst r;simp [Unary.binaryConfig,ca,counterEmpty]
    · by_cases a : r=accumulator
      · subst r;simp [Unary.binaryConfig,Ne.symm ca]
      · by_cases s : r=scratch
        · subst r;simp [Unary.binaryConfig,Ne.symm cs,Ne.symm as,scratchEmpty]
        · simp [Unary.binaryConfig,c,a,s]
  rw [initial] at cycle
  have conversion : Executes (ofProgram (Unary.toBinaryProgram extra counter accumulator scratch))
      (Function.update store counter [true]) (4*Machine.carryLength (store accumulator)+5)
      (Function.update store accumulator (Machine.increment (store accumulator))) :=
    ⟨_,cycle,Unary.toBinary_halted _ _ _ _ _ _ _ _,result⟩
  have composed:=pushing.sequence conversion
  convert composed using 1 <;> first | rfl | omega
theorem increment_cost (bits : List Bool) :
    4*Machine.carryLength bits+7≤4*bits.length+7 := by
  have bounded:=Machine.carryLength_le bits
  omega
theorem increment_natural (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter≠accumulator) (cs : counter≠scratch) (as : accumulator≠scratch)
    (store : Fin (extra+3)→List Bool) (counterEmpty : store counter=[]) (scratchEmpty : store scratch=[])
    (value : Nat) (encoded : store accumulator=value.bits) :
    ∃ time ≤ 4*value.size+7,Executes (incrementRoutine extra counter accumulator scratch) store time
      (Function.update store accumulator (value+1).bits) := by
  have executed:=increment_executes extra counter accumulator scratch ca cs as store counterEmpty scratchEmpty
  rw [encoded,Machine.increment_bits] at executed
  exact ⟨_,by simpa only [Encoding.bits_length] using increment_cost value.bits,executed⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.ProtocolSchedule
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {extra : Nat}
theorem halve_executes (target : Fin (extra+2)) (store : Store extra) (n : Nat)
    (source:store target=n.bits) :
    Executes (discardBit target) store 1 (Function.update store target (n/2).bits) := by
  have run:=discardBit_executes target store
  rw [source,←Nat.div2_bits_eq_tail,Nat.div2_val] at run
  exact run
abbrev splitRound (source output : Fin (extra+2)) : Routine extra :=
  branchRoutine source (pushBit output true) (pushBit output false)
theorem splitRound_word_executes (source output : Fin (extra+2)) (different:source≠output)
    (store : Store extra) :
    Executes (splitRound source output) store 2
      (Function.update (Function.update store source (store source).tail) output
        ((store source).headI::store output)) := by
  cases bits:store source with
  | nil=>
    have a:=pushBit_executes output false store
    have run:=branch_executes_empty source (pushBit output true) (pushBit output false)
      store _ 1 bits a
    have restored:Function.update store source []=store := by rw [←bits,Function.update_eq_self]
    simpa only [bits,List.tail_nil,List.headI_nil,restored,show (default:Bool)=false from rfl] using run
  | cons bit rest=>
    let consumed:=Function.update store source rest
    have target:consumed output=store output := by simp [consumed,Ne.symm different]
    have a:=pushBit_executes output bit consumed
    rw [target] at a
    cases bit with
    | false=>
      exact branch_executes_false source (pushBit output true) (pushBit output false)
        store _ rest 1 bits (by simpa only [bits,List.tail_cons,List.headI_cons] using a)
    | true=>
      exact branch_executes_true source (pushBit output true) (pushBit output false)
        store _ rest 1 bits (by simpa only [bits,List.tail_cons,List.headI_cons] using a)
theorem splitRound_executes (source output : Fin (extra+2)) (different:source≠output)
    (store : Store extra) (n : Nat) (encoded:store source=n.bits) :
    Executes (splitRound source output) store 2
      (Function.update (Function.update store source (n/2).bits) output
        (decide (n%2=1)::store output)) := by
  have run:=splitRound_word_executes source output different store
  rw [encoded,←Nat.div2_bits_eq_tail,Nat.div2_val,←Nat.bodd_eq_bits_head] at run
  have parity:n.bodd=decide (n%2=1) := by
    rw [Nat.mod_two_of_bodd]
    cases n.bodd <;> rfl
  rwa [parity] at run
abbrev ceilHalf (extra : Nat) (counter value scratch : Fin (extra+3)) : Routine (extra+1) :=
  sequence (DagValidation.incrementRoutine extra counter value scratch) (discardBit value)
theorem ceilHalf_executes (extra : Nat) (counter value scratch : Fin (extra+3))
    (cv:counter≠value) (cs:counter≠scratch) (vs:value≠scratch)
    (store : Store (extra+1)) (emptyCounter:store counter=[]) (emptyScratch:store scratch=[])
    (n : Nat) (encoded:store value=n.bits) :
    ∃ time≤ 4*n.size+9,
      Executes (ceilHalf extra counter value scratch) store time
        (Function.update store value ((n+1)/2).bits) := by
  obtain ⟨time,bound,a⟩:=DagValidation.increment_natural extra counter value scratch cv cs vs store
    emptyCounter emptyScratch n encoded
  have b:=halve_executes value (Function.update store value (n+1).bits) (n+1) (by simp)
  rw [Function.update_idem] at b
  exact ⟨_,by omega,a.sequence b⟩
end Counting.StackMachine.ProtocolSchedule
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.ProtocolSchedule
def candidateFromParity (leaders round : Nat) : Option (Nat×Nat) :=
  if leaders=0 ∨ round≤ leaders then none
  else if leaders=1 then
    if round%2=1 then some (round/2+1,round/2+1) else none
  else if round%2=1 then none
  else if round/2+1≤ leaders then none else some (round/2+1,round/2)
theorem candidateFromParity_eq (leaders round : Nat) :
    candidateFromParity leaders round=Executable.candidateAt leaders round := by
  have remainder:=Nat.mod_lt round (by decide:0<2)
  by_cases early:leaders=0 ∨ round≤ leaders
  · simp [candidateFromParity,Executable.candidateAt,early]
  · by_cases single:leaders=1
    · by_cases odd:round%2=1
      · have half:(round+1)/2=round/2+1 := by omega
        simp [candidateFromParity,Executable.candidateAt,single,odd,half]
      · simp [candidateFromParity,Executable.candidateAt,single,odd]
    · by_cases odd:round%2=1
      · simp [candidateFromParity,Executable.candidateAt,early,single,odd]
      · have even:round%2=0 := by omega
        by_cases small:round/2+1≤ leaders
        · simp [candidateFromParity,Executable.candidateAt,early,single,even,small,Nat.not_lt.mpr small]
        · have large:leaders<round/2+1 := by omega
          simp [candidateFromParity,Executable.candidateAt,early,single,even,small,large]
end Counting.StackMachine.ProtocolSchedule
end
section
namespace Counting.Complexity
open Machine
abbrev Word := List Bool
abbrev Language := Set Word
def polynomial (coefficient exponent length : Nat) : Nat := coefficient * (length + 1) ^ exponent
def RunsIn (program : Program) (bound : Nat → Nat) : Prop :=
  ∀ input, ∃ steps output, steps ≤ bound input.length ∧ HaltsAt program input steps output
def DecidesIn (program : Program) (language : Language) (bound : Nat → Nat) : Prop :=
  RunsIn program bound ∧ ∀ input, Accepts program input ↔ input ∈ language
def ComputesIn (program : Program) (function : Word → Word) (bound : Nat → Nat) : Prop :=
  ∀ input, ∃ steps output, steps ≤ bound input.length ∧ HaltsAt program input steps output ∧
    output.tape.denotes.right₀ = Turing.ListBlank.mk ((function input).map bitSymbol)
def ComputesCleanIn (program : Program) (function : Word → Word) (bound : Nat → Nat) : Prop :=
  ∀ input, ∃ steps output, steps ≤ bound input.length ∧ HaltsAt program input steps output ∧
    output.tape.denotes = Turing.Tape.mk₁ ((function input).map bitSymbol)
theorem ComputesCleanIn.toComputesIn {program : Program} {function : Word → Word} {bound : Nat → Nat}
    (clean : ComputesCleanIn program function bound) : ComputesIn program function bound := by
  intro input
  obtain ⟨steps, output, cost, halted, tape⟩ := clean input
  refine ⟨steps, output, cost, halted, ?_⟩
  rw [tape]
  exact Turing.Tape.mk'_right₀ _ _
def P (language : Language) : Prop :=
  ∃ program coefficient exponent, DecidesIn program language (polynomial coefficient exponent)
def NP (language : Language) : Prop :=
  ∃ verifier timeCoefficient timeExponent witnessCoefficient witnessExponent,
    RunsIn verifier (polynomial timeCoefficient timeExponent) ∧
    ∀ input, input ∈ language ↔ ∃ witness : Word,
      witness.length ≤ polynomial witnessCoefficient witnessExponent input.length ∧
        Accepts verifier (Encoding.pairWords input witness)
def coNP (language : Language) : Prop := NP languageᶜ
def ManyOnePoly (source target : Language) : Prop :=
  ∃ function program coefficient exponent,
    ComputesCleanIn program function (polynomial coefficient exponent) ∧
      ∀ input, input ∈ source ↔ function input ∈ target
def NPHard (language : Language) : Prop := ∀ source, NP source → ManyOnePoly source language
def NPComplete (language : Language) : Prop := NP language ∧ NPHard language
def coNPHard (language : Language) : Prop := ∀ source, coNP source → ManyOnePoly source language
def coNPComplete (language : Language) : Prop := coNP language ∧ coNPHard language
def PNeNP : Prop := ¬ ∀ language, P language ↔ NP language
def encodedLanguage {α : Type} (codec : Encoding.Codec α) (property : α → Prop) : Language :=
  {input | ∃ value, codec.encode value = input ∧ property value}
theorem encodedLanguage_iff {α : Type} (codec : Encoding.Codec α) (property : α → Prop) (value : α) :
    codec.encode value ∈ encodedLanguage codec property ↔ property value := by
  constructor
  · rintro ⟨other, same, positive⟩
    exact codec.injective same ▸ positive
  · exact fun positive => ⟨value, rfl, positive⟩
theorem malformed_not_mem {α : Type} (codec : Encoding.Codec α) (property : α → Prop) (input : Word)
    (malformed : ∀ value, codec.encode value ≠ input) : input ∉ encodedLanguage codec property := by
  rintro ⟨value, same, _⟩
  exact malformed value same
theorem increment_computesIn : ComputesIn incrementProgram increment (polynomial 3 1) := by
  intro input
  refine ⟨3 * carryLength input + 3, _, ?_, increment_halts input, increment_output input⟩
  simpa only [polynomial, pow_one, Nat.mul_add, Nat.mul_one] using increment_steps_le input
end Counting.Complexity
end
section
namespace Counting.Machine
theorem blank_list_denotes (count : Nat) :
    Turing.ListBlank.mk (List.replicate count Symbol.blank) = Turing.ListBlank.mk ([] : List Symbol) := by
  apply Turing.ListBlank.ext
  intro position
  simp only [Turing.ListBlank.nth_mk]
  by_cases inside : position < count
  · rw [List.getI_eq_getElem _ (by simpa using inside)]
    simp
    rfl
  · rw [List.getI_eq_default _ (by simpa using Nat.le_of_not_gt inside)]
    simp
theorem increment_output_clean (bits : List Bool) :
    (rewindEnd ((increment bits).map bitSymbol)).tape.denotes =
      Turing.Tape.mk₁ ((increment bits).map bitSymbol) := by
  have nonempty : increment bits ≠ [] := by rw [increment_eq]; simp
  cases encoded : (increment bits).map bitSymbol with
  | nil => simp only [List.map_eq_nil_iff] at encoded; exact (nonempty encoded).elim
  | cons head tail =>
      have blank := blank_list_denotes 1
      change (⟨head, Turing.ListBlank.mk [.blank], Turing.ListBlank.mk tail⟩ : Turing.Tape Symbol) =
        ⟨head, Turing.ListBlank.mk [], Turing.ListBlank.mk tail⟩
      exact congrArg (fun left => (⟨head,left,Turing.ListBlank.mk tail⟩ : Turing.Tape Symbol)) blank
theorem increment_computesCleanIn :
    Complexity.ComputesCleanIn incrementProgram increment (Complexity.polynomial 3 1) := by
  intro input
  refine ⟨3*carryLength input+3, _, ?_, increment_halts input, increment_output_clean input⟩
  simpa only [Complexity.polynomial, pow_one, Nat.mul_add, Nat.mul_one] using increment_steps_le input
theorem increment_natural_clean (n : Nat) :
    ∃ steps output, steps ≤ 3*n.size+3 ∧ HaltsAt incrementProgram n.bits steps output ∧
      output.tape.denotes = Turing.Tape.mk₁ ((n+1).bits.map bitSymbol) := by
  refine ⟨_, _, ?_, increment_halts n.bits, ?_⟩
  · simpa only [Encoding.bits_length] using increment_steps_le n.bits
  · rw [← increment_bits]
    exact increment_output_clean n.bits
end Counting.Machine
end
section
namespace Counting.Machine
def compareColumn (previous a b : Bool) : Bool := if a = b then previous else !a
def compareColumns (previous : Bool) : List Bool → Bool
  | [] => previous
  | [a] => compareColumn previous a false
  | a::b::rest => compareColumns (compareColumn previous a b) rest
def evenBits : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | a::_::rest => a::evenBits rest
def oddBits : List Bool → List Bool
  | [] => []
  | [_] => []
  | _::b::rest => b::oddBits rest
theorem compareColumns_correct (previous : Bool) (input : List Bool) :
    compareColumns previous input = true ↔
      Encoding.value (evenBits input) < Encoding.value (oddBits input) ∨
      (Encoding.value (evenBits input) = Encoding.value (oddBits input) ∧ previous = true) := by
  induction input using List.twoStepInduction generalizing previous with
  | nil => simp [compareColumns, evenBits, oddBits, Encoding.value]
  | singleton a =>
      cases a <;> cases previous <;> simp [compareColumns, compareColumn, evenBits, oddBits, Encoding.value]
  | cons_cons a b rest ih _ =>
      rw [compareColumns, ih]
      cases a <;> cases b <;> cases previous <;>
        simp [compareColumn, evenBits, oddBits, Encoding.value, Nat.bit_val] <;> omega
theorem compareColumns_le (input : List Bool) :
    compareColumns true input = true ↔ Encoding.value (evenBits input) ≤ Encoding.value (oddBits input) := by
  rw [compareColumns_correct]
  simp only [and_true]
  omega
def comparisonProgram : Program where
  states := 12
  code state symbol := match state.val, symbol with
    | 0, .zero => some (2, .write .blank)
    | 0, .one => some (3, .write .blank)
    | 0, .blank => some (12, .write .one)
    | 1, .zero => some (4, .write .blank)
    | 1, .one => some (5, .write .blank)
    | 1, .blank => some (12, .write .zero)
    | 2, _ => some (6, .move .right)
    | 3, _ => some (7, .move .right)
    | 4, _ => some (8, .move .right)
    | 5, _ => some (9, .move .right)
    | 6, .zero | 6, .one => some (10, .write .blank)
    | 6, .blank => some (12, .write .one)
    | 7, .zero => some (11, .write .blank)
    | 7, .one => some (10, .write .blank)
    | 7, .blank => some (12, .write .zero)
    | 8, .zero => some (11, .write .blank)
    | 8, .one => some (10, .write .blank)
    | 8, .blank => some (12, .write .zero)
    | 9, .zero | 9, .one => some (11, .write .blank)
    | 9, .blank => some (12, .write .zero)
    | 10, _ => some (0, .move .right)
    | 11, _ => some (1, .move .right)
    | _, _ => none
  accept state := state == 12
def compareStart (previous : Bool) (left : List Symbol) (input : List Bool) : Config comparisonProgram :=
  ⟨if previous then 0 else 1, ⟨left, (input.map bitSymbol).headD .blank, (input.map bitSymbol).tail⟩⟩
def compareEnd (previous : Bool) (left : List Symbol) (input : List Bool) : Config comparisonProgram :=
  ⟨12, ⟨List.replicate input.length .blank ++ left, bitSymbol (compareColumns previous input), []⟩⟩
theorem comparison_scan (previous : Bool) (left : List Symbol) (input : List Bool) :
    run (step comparisonProgram) (2*input.length+1) (compareStart previous left input) =
      some (compareEnd previous left input) := by
  induction input using List.twoStepInduction generalizing previous left with
  | nil => cases previous <;> rfl
  | singleton a => cases previous <;> cases a <;> rfl
  | cons_cons a b rest ih _ =>
      have time : 2*(a::b::rest).length+1 = 4+(2*rest.length+1) := by simp only [List.length_cons]; omega
      rw [time, run_add]
      have first : run (step comparisonProgram) 4 (compareStart previous left (a::b::rest)) =
          some (compareStart (compareColumn previous a b) (.blank::.blank::left) rest) := by
        cases previous <;> cases a <;> cases b <;> rfl
      rw [first, Option.bind_some, ih]
      simp only [compareEnd, compareColumns, List.length_cons, List.replicate_succ', List.append_assoc,
        List.singleton_append]
      rfl
theorem comparison_halts (input : List Bool) :
    HaltsAt comparisonProgram input (2*input.length+1) (compareEnd true [] input) :=
  ⟨comparison_scan true [] input, rfl⟩
theorem comparison_clean (input : List Bool) :
    (compareEnd true [] input).tape.denotes =
      Turing.Tape.mk₁ ((Encoding.boolean.encode (compareColumns true input)).map bitSymbol) := by
  change (⟨bitSymbol (compareColumns true input),
    Turing.ListBlank.mk (List.replicate input.length .blank ++ []),
    Turing.ListBlank.mk []⟩ : Turing.Tape Symbol) =
    ⟨bitSymbol (compareColumns true input), Turing.ListBlank.mk [], Turing.ListBlank.mk []⟩
  rw [List.append_nil, blank_list_denotes]
theorem comparison_computesCleanIn :
    Complexity.ComputesCleanIn comparisonProgram
      (fun input => Encoding.boolean.encode (compareColumns true input))
      (fun length => 2*length+1) := by
  intro input
  exact ⟨_, _, le_rfl, comparison_halts input, comparison_clean input⟩
def interleave : List Bool → List Bool → List Bool
  | [], [] => []
  | a::first, [] => a::false::interleave first []
  | [], b::second => false::b::interleave [] second
  | a::first, b::second => a::b::interleave first second
theorem interleave_values (first second : List Bool) :
    Encoding.value (evenBits (interleave first second)) = Encoding.value first ∧
      Encoding.value (oddBits (interleave first second)) = Encoding.value second := by
  induction first generalizing second with
  | nil =>
      induction second with
      | nil => simp [interleave, evenBits, oddBits, Encoding.value]
      | cons b second ih =>
          simp [interleave, evenBits, oddBits, Encoding.value, ih.1, ih.2]
  | cons a first ih =>
      cases second with
      | nil =>
          obtain ⟨left,right⟩ := ih []
          simp [interleave, evenBits, oddBits, Encoding.value, left, right]
      | cons b second =>
          obtain ⟨left,right⟩ := ih second
          simp [interleave, evenBits, oddBits, Encoding.value, left, right]
theorem comparison_natural (first second : Nat) :
    compareColumns true (interleave first.bits second.bits) = decide (first ≤ second) := by
  apply Bool.eq_iff_iff.mpr
  rw [compareColumns_le, (interleave_values first.bits second.bits).1,
    (interleave_values first.bits second.bits).2, Encoding.value_bits, Encoding.value_bits, decide_eq_true_eq]
theorem interleave_length_le (first second : List Bool) :
    (interleave first second).length ≤ 2*(first.length+second.length) := by
  induction first generalizing second with
  | nil =>
      induction second with
      | nil => simp [interleave]
      | cons bit second ih => simp only [interleave, List.length_cons, List.length_nil] at *; omega
  | cons bit first ih =>
      cases second with
      | nil =>
          have bound := ih []
          simp only [interleave, List.length_cons, List.length_nil] at *
          omega
      | cons other second =>
          have bound := ih second
          simp only [interleave, List.length_cons] at *
          omega
theorem comparison_natural_clean (first second : Nat) :
    ∃ steps output, steps ≤ 4*(first.size+second.size)+1 ∧
      HaltsAt comparisonProgram (interleave first.bits second.bits) steps output ∧
      output.tape.denotes = Turing.Tape.mk₁
        ((Encoding.boolean.encode (decide (first ≤ second))).map bitSymbol) := by
  refine ⟨_, _, ?_, comparison_halts _, ?_⟩
  · have bound := interleave_length_le first.bits second.bits
    simp only [Encoding.bits_length] at bound
    omega
  · rw [← comparison_natural]
    exact comparison_clean _
end Counting.Machine
end
section
namespace Counting.StackMachine.Binary
def compareBits (previous : Bool) : List Bool → List Bool → Bool
  | [], [] => previous
  | a::as, [] => compareBits (Machine.compareColumn previous a false) as []
  | [], b::bs => compareBits (Machine.compareColumn previous false b) [] bs
  | a::as, b::bs => compareBits (Machine.compareColumn previous a b) as bs
theorem compareBits_correct (previous : Bool) (first second : List Bool) :
    compareBits previous first second = true ↔
      Encoding.value first < Encoding.value second ∨
      (Encoding.value first = Encoding.value second ∧ previous = true) := by
  induction first generalizing previous second with
  | nil =>
      induction second generalizing previous with
      | nil => simp [compareBits,Encoding.value]
      | cons b bs ih =>
          rw [compareBits,ih]
          cases b <;> cases previous <;> simp [Machine.compareColumn,Encoding.value,Nat.bit_val] <;> omega
  | cons a as ih =>
      cases second with
      | nil =>
          rw [compareBits,ih]
          cases a <;> cases previous <;> simp [Machine.compareColumn,Encoding.value,Nat.bit_val]
      | cons b bs =>
          rw [compareBits,ih]
          cases a <;> cases b <;> cases previous <;>
            simp [Machine.compareColumn,Encoding.value,Nat.bit_val] <;> omega
theorem compareBits_le (first second : List Bool) :
    compareBits true first second = true ↔ Encoding.value first ≤ Encoding.value second := by
  rw [compareBits_correct]
  simp only [and_true]
  omega
theorem compareBits_lt (first second : List Bool) :
    compareBits false first second = true ↔ Encoding.value first < Encoding.value second := by
  rw [compareBits_correct]
  simp
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
theorem copy_executes (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (store : Fin (extra+3) → List Bool) (work : store temporary = []) :
    Executes (ofProgram (ListPrograms.copyProgram extra source target temporary)) store
      (5*(store source).length+2) (Function.update store target (store source++store target)) := by
  have start : ListPrograms.copyConfig extra source target temporary 0 store (store source) (store target) [] =
      (⟨0,store⟩ : Config (ListPrograms.copyProgram extra source target temporary)) := by
    apply congrArg (Config.mk _)
    funext register
    by_cases a : register = source
    · subst register; simp
    · by_cases b : register = target
      · subst register; simp [a]
      · by_cases c : register = temporary
        · subst register; simp [a,b,work]
        · simp [a,b,c]
  refine ⟨ListPrograms.copyConfig extra source target temporary 8 store (store source) (store source++store target) [],
    ?_,ListPrograms.copy_halted _ _ _ _ _ _ _ _,?_⟩
  · rw [← start]
    exact ListPrograms.copy_run extra source target temporary st sw tw store (store source) (store target)
  · funext register
    dsimp only [ListPrograms.copyConfig]
    split_ifs <;> simp_all [Function.update]
    all_goals (intro equal; exact False.elim (st equal))
theorem reverse_executes (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (store : Fin (extra+2) → List Bool) :
    Executes (ofProgram (ListPrograms.reverseProgram extra source target)) store
      (2*(store source).length+1)
      (Function.update (Function.update store source []) target ((store source).reverse++store target)) := by
  have start : ListPrograms.reverseConfig extra source target 0 store (store source) (store target) =
      (⟨0,store⟩ : Config (ListPrograms.reverseProgram extra source target)) := by
    apply congrArg (Config.mk _)
    funext register
    by_cases a : register = source
    · subst register; simp
    · by_cases b : register = target
      · subst register; simp [a]
      · simp [a,b]
  refine ⟨ListPrograms.reverseConfig extra source target 3 store [] ((store source).reverse++store target),
    ?_,ListPrograms.reverse_halted _ _ _ _ _ _,?_⟩
  · rw [← start]
    exact ListPrograms.reverse_run extra source target distinct store (store source) (store target)
  · funext register
    dsimp only [ListPrograms.reverseConfig]
    split_ifs <;> simp_all [Function.update]
    all_goals (intro equal; exact False.elim (distinct equal))
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
def compareProgram (extra : Nat) (first second output : Fin (extra+3)) : Program where
  extraRegisters := extra+1
  states := 10
  code state := match state.val with
    | 0 => .pop first 6 2 4
    | 1 => .pop first 7 3 5
    | 2 => .pop second 0 0 0
    | 3 => .pop second 1 1 0
    | 4 => .pop second 1 1 0
    | 5 => .pop second 1 1 1
    | 6 => .pop second 9 0 0
    | 7 => .pop second 8 1 0
    | 8 => .push output false 10
    | 9 => .push output true 10
    | _ => .halt
def compareControl (extra : Nat) (first second output : Fin (extra+3)) (previous : Bool) :
    Control (compareProgram extra first second output) := if previous then 0 else 1
def compareConfig (extra : Nat) (first second output : Fin (extra+3))
    (state : Control (compareProgram extra first second output))
    (base : Fin (extra+3) → List Bool) (a b result : List Bool) :
    Config (compareProgram extra first second output) :=
  ⟨state, fun r => if r=first then a else if r=second then b else if r=output then result else base r⟩
theorem compare_pair (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (previous a b : Bool) (as bs result : List Bool) :
    Machine.run (step (compareProgram extra first second output)) 2
      (compareConfig extra first second output (compareControl extra first second output previous) base (a::as) (b::bs) result) =
      some (compareConfig extra first second output (compareControl extra first second output (Machine.compareColumn previous a b))
        base as bs result) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases previous <;> cases a <;> cases b <;>
    dsimp [Machine.run, step, compareProgram, compareConfig, compareControl, Machine.compareColumn]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem compare_left (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (previous a : Bool) (as result : List Bool) :
    Machine.run (step (compareProgram extra first second output)) 2
      (compareConfig extra first second output (compareControl extra first second output previous) base (a::as) [] result) =
      some (compareConfig extra first second output (compareControl extra first second output (Machine.compareColumn previous a false))
        base as [] result) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases previous <;> cases a <;>
    dsimp [Machine.run, step, compareProgram, compareConfig, compareControl, Machine.compareColumn]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem compare_right (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (previous b : Bool) (bs result : List Bool) :
    Machine.run (step (compareProgram extra first second output)) 2
      (compareConfig extra first second output (compareControl extra first second output previous) base [] (b::bs) result) =
      some (compareConfig extra first second output (compareControl extra first second output (Machine.compareColumn previous false b))
        base [] bs result) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases previous <;> cases b <;>
    dsimp [Machine.run, step, compareProgram, compareConfig, compareControl, Machine.compareColumn]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem compare_empty (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (previous : Bool) (result : List Bool) :
    Machine.run (step (compareProgram extra first second output)) 3
      (compareConfig extra first second output (compareControl extra first second output previous) base [] [] result) =
      some (compareConfig extra first second output 10 base [] [] (previous::result)) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases previous <;> dsimp [Machine.run,step,compareProgram,compareConfig,compareControl]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    try funext r
    try by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem compare_run (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (previous : Bool) (a b result : List Bool) :
    Machine.run (step (compareProgram extra first second output)) (2*max a.length b.length+3)
      (compareConfig extra first second output (compareControl extra first second output previous) base a b result) =
      some (compareConfig extra first second output 10 base [] [] (compareBits previous a b::result)) := by
  induction a generalizing previous b with
  | nil =>
      induction b generalizing previous with
      | nil => simpa only [List.length_nil,Nat.zero_max,Nat.mul_zero,Nat.zero_add,compareBits] using
          compare_empty _ _ _ _ fs fo so base previous result
      | cons b bs ih =>
          have time : 2*max (([] : List Bool).length) (b::bs).length+3 = 2+(2*max (([] : List Bool).length) bs.length+3) := by simp; omega
          rw [time,Machine.run_add,compare_right _ _ _ _ fs fo so,Option.bind_some,ih]
          simp only [compareBits]
  | cons a as ih =>
      cases b with
      | nil =>
          have time : 2*max (a::as).length (([] : List Bool).length)+3 = 2+(2*max as.length (([] : List Bool).length)+3) := by simp; omega
          rw [time,Machine.run_add,compare_left _ _ _ _ fs fo so,Option.bind_some,ih]
          simp only [compareBits]
      | cons b bs =>
          have time : 2*max (a::as).length (b::bs).length+3 = 2+(2*max as.length bs.length+3) := by
            simp only [List.length_cons]
            omega
          rw [time,Machine.run_add,compare_pair _ _ _ _ fs fo so,Option.bind_some,ih]
          simp only [compareBits]
theorem compare_halted (extra : Nat) (first second output : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (a b result : List Bool) :
    step (compareProgram extra first second output) (compareConfig extra first second output 10 base a b result) = none := rfl
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
open Binary
theorem binary_compare_executes (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (store : Fin (extra+3) → List Bool) :
    Executes (ofProgram (Binary.compareProgram extra first second output)) store (2*max (store first).length (store second).length+3)
        (Function.update (Function.update (Function.update store first []) second []) output
          (compareBits true (store first) (store second)::store output)) := by
  have start : Binary.compareConfig extra first second output 0 store (store first) (store second) (store output) =
      (⟨0,store⟩ : Config (Binary.compareProgram extra first second output)) := by
    apply congrArg (Config.mk _)
    funext register
    by_cases a : register=first
    · subst register; simp
    · by_cases b : register=second
      · subst register; simp [a]
      · by_cases c : register=output
        · subst register; simp [a,b]
        · simp [a,b,c]
  have executed := Binary.compare_run extra first second output fs fo so store true
    (store first) (store second) (store output)
  refine ⟨Binary.compareConfig extra first second output 10 store [] []
      (compareBits true (store first) (store second)::store output),?_,
    Binary.compare_halted _ _ _ _ _ _ _ _,?_⟩
  · rw [← start]
    exact executed
  · funext register
    dsimp only [Binary.compareConfig]
    by_cases a : register=first
    · subst register
      simp [Function.update]
      all_goals (intro equal; exact False.elim (fo equal))
    · by_cases b : register=second
      · subst register
        simp [Function.update,a]
        all_goals (intro equal; exact False.elim (so equal))
      · by_cases c : register=output
        · subst register; simp [Function.update,a,b]
        · simp [Function.update,a,b,c]
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
def preservingComparison (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4) :=
  Routine.sequence
    (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 0) (roles 3) (roles 5)))
    (Routine.sequence
      (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 1) (roles 4) (roles 5)))
      (Routine.ofProgram (compareProgram (extra+3) (roles 3) (roles 4) (roles 2))))
def preservingCompareCost (a b : List Bool) : Nat := 5*a.length+2+1+(5*b.length+2+1+(2*max a.length b.length+3))
theorem preservingCompareCost_le (a b : List Bool) : preservingCompareCost a b ≤ 7*(a.length+b.length)+9 := by
  have bounded : max a.length b.length ≤ a.length+b.length := by omega
  dsimp only [preservingCompareCost]
  omega
theorem preservingComparison_executes (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6))
    (store : Fin (extra+6) → List Bool)
    (leftEmpty : store (roles 3) = []) (rightEmpty : store (roles 4) = [])
    (workEmpty : store (roles 5) = []) :
    Routine.Executes (preservingComparison extra roles) store
      (preservingCompareCost (store (roles 0)) (store (roles 1)))
      (Function.update store (roles 2) (compareBits true (store (roles 0)) (store (roles 1))::store (roles 2))) := by
  have distinct (i j : Fin 6) (h : i ≠ j) : roles i ≠ roles j :=
    fun equal => h (roles.injective equal)
  let first := Function.update store (roles 3) (store (roles 0))
  let second := Function.update first (roles 4) (store (roles 1))
  have copiedLeft : Routine.Executes
      (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 0) (roles 3) (roles 5)))
      store (5*(store (roles 0)).length+2) first := by
    simpa +instances only [ListPrograms.copyProgram,first,leftEmpty,List.append_nil] using
      Routine.copy_executes (extra+3) (roles 0) (roles 3) (roles 5)
        (distinct 0 3 (by decide)) (distinct 0 5 (by decide)) (distinct 3 5 (by decide)) store workEmpty
  have firstAt (i : Fin 6) (h : i ≠ 3) : first (roles i) = store (roles i) := by
    simp only [first,Function.update_of_ne (distinct i 3 h)]
  have copiedRight : Routine.Executes
      (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 1) (roles 4) (roles 5)))
      first (5*(store (roles 1)).length+2) second := by
    have run := Routine.copy_executes (extra+3) (roles 1) (roles 4) (roles 5)
      (distinct 1 4 (by decide)) (distinct 1 5 (by decide)) (distinct 4 5 (by decide)) first
      (by rw [firstAt 5 (by decide),workEmpty])
    simpa +instances only [ListPrograms.copyProgram,firstAt 1 (by decide),firstAt 4 (by decide),rightEmpty,List.append_nil,second] using run
  have secondLeft : second (roles 3) = store (roles 0) := by
    simp only [second,Function.update_of_ne (distinct 3 4 (by decide)),first,Function.update_self]
  have secondRight : second (roles 4) = store (roles 1) := by simp only [second,Function.update_self]
  have secondOutput : second (roles 2) = store (roles 2) := by
    simp only [second,Function.update_of_ne (distinct 2 4 (by decide)),firstAt 2 (by decide)]
  have compared := Routine.binary_compare_executes (extra+3) (roles 3) (roles 4) (roles 2)
    (distinct 3 4 (by decide)) (distinct 3 2 (by decide)) (distinct 4 2 (by decide)) second
  simp +instances only [compareProgram] at compared
  rw [secondLeft,secondRight,secondOutput] at compared
  have restored : Function.update (Function.update second (roles 3) []) (roles 4) [] = store := by
    funext r
    by_cases a : r=roles 3
    · subst r
      simp only [Function.update_of_ne (distinct 3 4 (by decide)),Function.update_self,leftEmpty]
    · by_cases b : r=roles 4
      · subst r; simp only [Function.update_self,rightEmpty]
      · simp only [Function.update_of_ne b,Function.update_of_ne a,second,first]
  rw [restored] at compared
  exact copiedLeft.sequence (copiedRight.sequence compared)
end Counting.StackMachine.Binary
end
section
namespace Counting.Machine
def Tape.span (tape : Tape) : Nat := tape.left.length + 1 + tape.right.length
theorem Tape.write_span (tape : Tape) (symbol : Symbol) : (tape.write symbol).span = tape.span := rfl
theorem Tape.move_span (tape : Tape) (direction : Turing.Dir) :
    (tape.move direction).span ≤ tape.span + 1 := by
  cases direction <;> cases tape with
  | mk left head right =>
      cases left <;> cases right <;> simp [Tape.move, Tape.span] <;> omega
theorem step_span {program : Program} {first second : Config program}
    (success : step program first = some second) : second.tape.span ≤ first.tape.span + 1 := by
  unfold step at success
  obtain ⟨pair, _, equal⟩ := Option.map_eq_some_iff.mp success
  rcases pair with ⟨control, action⟩
  subst second
  cases action with
  | move direction => exact first.tape.move_span direction
  | write symbol => simp only [Tape.write_span]; omega
theorem run_span {program : Program} (steps : Nat) {first second : Config program}
    (success : run (step program) steps first = some second) :
    second.tape.span ≤ first.tape.span + steps := by
  induction steps generalizing first with
  | zero => have equal := Option.some.inj success; subst second; omega
  | succ steps ih =>
      cases next : step program first with
      | none => simp only [run, next, Option.bind_none] at success; contradiction
      | some middle =>
          have rest : run (step program) steps middle = some second := by
            simpa only [run, next, Option.bind_some] using success
          have firstBound := step_span next
          have restBound := ih rest
          omega
theorem initial_span (program : Program) (input : List Bool) :
    (initial program input).tape.span ≤ input.length + 1 := by
  cases input <;> simp [initial, Tape.ofWord, Tape.span]
  omega
theorem run_input_span {program : Program} {input : List Bool} {steps : Nat} {output : Config program}
    (halted : HaltsAt program input steps output) : output.tape.span ≤ input.length + steps + 1 := by
  have first := initial_span program input
  have bound := run_span steps halted.1
  omega
theorem binary_length_le_representation (symbols : List Symbol) (bits : List Bool)
    (same : Turing.ListBlank.mk symbols = Turing.ListBlank.mk (bits.map bitSymbol)) :
    bits.length ≤ symbols.length := by
  by_contra tooLong
  have inside : symbols.length < (bits.map bitSymbol).length := by
    simp only [List.length_map]
    omega
  have equal := congrArg (fun tape : Turing.ListBlank Symbol => tape.nth symbols.length) same
  simp only [Turing.ListBlank.nth_mk, List.getI_eq_default symbols (Nat.le_refl _),
    List.getI_eq_getElem _ inside, List.getElem_map] at equal
  exact bitSymbol_ne_blank _ equal.symm
theorem output_length_le_span (tape : Tape) (bits : List Bool)
    (output : tape.denotes.right₀ = Turing.ListBlank.mk (bits.map bitSymbol)) :
    bits.length ≤ tape.span := by
  have bound := binary_length_le_representation (tape.head :: tape.right) bits output
  simp only [List.length_cons] at bound
  unfold Tape.span
  omega
theorem output_length_le_steps {program : Program} {input outputBits : List Bool} {steps : Nat}
    {output : Config program} (halted : HaltsAt program input steps output)
    (tape : output.tape.denotes.right₀ = Turing.ListBlank.mk (outputBits.map bitSymbol)) :
    outputBits.length ≤ input.length + steps + 1 :=
  (output_length_le_span output.tape outputBits tape).trans (run_input_span halted)
theorem run_transport (program : Program) (steps : Nat) (first other final : Config program)
    (same : first.denotes = other.denotes)
    (success : run (step program) steps first = some final) :
    ∃ output, run (step program) steps other = some output ∧ output.denotes = final.denotes := by
  have known := run_simulates program steps first
  rw [success, same, Option.map_some] at known
  have transported := run_simulates program steps other
  rw [← known] at transported
  exact Option.map_eq_some_iff.mp transported
theorem halt_transport {program : Program} {first other : Config program}
    (same : first.denotes = other.denotes) (halted : step program first = none) :
    step program other = none := by
  have known := step_simulates program first
  rw [halted, same, Option.map_none] at known
  have transported := step_simulates program other
  rw [← known] at transported
  exact Option.map_eq_none_iff.mp transported
end Counting.Machine
namespace Counting.Complexity
theorem ComputesIn.output_length {program : Machine.Program} {function : Word → Word} {bound : Nat → Nat}
    (computes : ComputesIn program function bound) (input : Word) :
    (function input).length ≤ input.length + bound input.length + 1 := by
  obtain ⟨steps, output, cost, halted, tape⟩ := computes input
  have length := Machine.output_length_le_steps halted tape
  omega
theorem ComputesCleanIn.output_length {program : Machine.Program} {function : Word → Word} {bound : Nat → Nat}
    (computes : ComputesCleanIn program function bound) (input : Word) :
    (function input).length ≤ input.length + bound input.length + 1 :=
  computes.toComputesIn.output_length input
end Counting.Complexity
end
section
namespace Counting.StackMachine
open Machine
def stores {registers : ℕ} (store : Fin registers → List Bool) : List (List Bool) :=
  (List.finRange registers).map store
def before {registers : ℕ} (store : Fin registers → List Bool) (register : Fin registers) : List Symbol :=
  ((stores store).take register.val).flatMap block
def after {registers : ℕ} (store : Fin registers → List Bool) (register : Fin registers) : List Symbol :=
  ((stores store).drop (register.val+1)).flatMap block
theorem stores_length {registers : ℕ} (store : Fin registers → List Bool) :
    (stores store).length = registers := by simp [stores]
theorem stores_get {registers : ℕ} (store : Fin registers → List Bool) (register : Fin registers) :
    (stores store)[register.val]'(by rw [stores_length]; exact register.isLt) = store register := by
  simp [stores]
theorem stores_split {registers : ℕ} (store : Fin registers → List Bool) (register : Fin registers) :
    stores store = (stores store).take register.val ++ store register :: (stores store).drop (register.val+1) := by
  rw [← stores_get store register, List.getElem_cons_drop,
    List.take_append_drop]
theorem stores_update {registers : ℕ} (store : Fin registers → List Bool) (register : Fin registers)
    (value : List Bool) : stores (Function.update store register value) =
      (stores store).take register.val ++ value :: (stores store).drop (register.val+1) := by
  unfold stores
  rw [(List.nodup_finRange registers).map_update, if_pos (by simp), List.idxOf_finRange,
    List.set_eq_take_append_cons_drop, if_pos (by simp)]
theorem encoded_eq_blocks {program : Program} (config : Config program) :
    config.encoded = .mark :: (stores config.store).flatMap block := by
  simp only [Config.encoded, stores, List.flatMap_map]
theorem encoded_split {program : Program} (config : Config program) (register : Register program) :
    config.encoded = .mark :: (before config.store register ++ block (config.store register) ++ after config.store register) := by
  rw [encoded_eq_blocks, stores_split config.store register]
  simp only [List.flatMap_append, List.flatMap_cons, before, after, List.append_assoc]
theorem encoded_update {program : Program} (config : Config program) (register : Register program)
    (value : List Bool) (control : Control program) :
    (⟨control, Function.update config.store register value⟩ : Config program).encoded =
      .mark :: (before config.store register ++ block value ++ after config.store register) := by
  rw [encoded_eq_blocks, stores_update]
  simp only [List.flatMap_append, List.flatMap_cons, before, after, List.append_assoc]
theorem blocks_ne_mark (values : List (List Bool)) :
    ∀ symbol ∈ values.flatMap block, symbol ≠ .mark := by
  intro symbol member
  obtain ⟨bits, _, present⟩ := List.mem_flatMap.mp member
  exact block_ne_mark bits symbol present
theorem blocks_ne_blank (values : List (List Bool)) :
    ∀ symbol ∈ values.flatMap block, symbol ≠ .blank := by
  intro symbol member
  obtain ⟨bits, _, present⟩ := List.mem_flatMap.mp member
  exact block_ne_blank bits symbol present
theorem split_length_bound {program : Program} (config : Config program) (register : Register program) :
    (before config.store register).length + (block (config.store register)).length +
      (after config.store register).length+1 = config.encoded.length := by
  rw [encoded_split config register]
  simp only [List.length_cons, List.length_append]
end Counting.StackMachine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine.FiniteControl
structure Config (State : Type) where
  control : State
  tape : Tape
def step {State : Type} (code : State → Symbol → Option (State × Turing.TM0.Stmt Symbol))
    (config : Config State) : Option (Config State) :=
  (code config.control config.tape.head).map (fun (control, action) =>
    ⟨control, match action with
      | .move direction => config.tape.move direction
      | .write symbol => config.tape.write symbol⟩)
def compile {State : Type} {states : Nat} (encode : State ≃ Fin (states+1))
    (code : State → Symbol → Option (State × Turing.TM0.Stmt Symbol))
    (accept : State → Bool) : Program where
  states := states
  code control symbol := (code (encode.symm control) symbol).map (fun (next, action) => (encode next,action))
  accept control := accept (encode.symm control)
def config {State : Type} {states : Nat} (encode : State ≃ Fin (states+1))
    (code : State → Symbol → Option (State × Turing.TM0.Stmt Symbol))
    (accept : State → Bool) (source : Config State) : Machine.Config (compile encode code accept) :=
  ⟨encode source.control, source.tape⟩
theorem step_compile {State : Type} {states : Nat} (encode : State ≃ Fin (states+1))
    (code : State → Symbol → Option (State × Turing.TM0.Stmt Symbol))
    (accept : State → Bool) (source : Config State) :
    Machine.step (compile encode code accept) (config encode code accept source) =
      (step code source).map (config encode code accept) := by
  simp only [Machine.step, compile, config, Equiv.symm_apply_apply, step, Option.map_map]
  rfl
theorem run_compile {State : Type} {states : Nat} (encode : State ≃ Fin (states+1))
    (code : State → Symbol → Option (State × Turing.TM0.Stmt Symbol))
    (accept : State → Bool) (steps : Nat) (source : Config State) :
    run (Machine.step (compile encode code accept)) steps (config encode code accept source) =
      (run (step code) steps source).map (config encode code accept) :=
  (run_simulation _ _ _ (fun source => (step_compile encode code accept source).symm) steps source).symm
theorem embed_step {State : Type} (code : State → Symbol → Option (State × Turing.TM0.Stmt Symbol))
    (program : Program) (label : Control program → State)
    (instructions : ∀ control symbol next action, program.code control symbol = some (next,action) →
      code (label control) symbol = some (label next,action))
    {first last : Machine.Config program} (success : Machine.step program first = some last) :
    step code ⟨label first.control, first.tape⟩ = some ⟨label last.control,last.tape⟩ := by
  obtain ⟨⟨next,action⟩,instruction,equal⟩ := Option.map_eq_some_iff.mp success
  subst last
  simp only [step, instructions _ _ _ _ instruction, Option.map_some]
  try rfl
theorem embed_run {State : Type} (code : State → Symbol → Option (State × Turing.TM0.Stmt Symbol))
    (program : Program) (label : Control program → State)
    (instructions : ∀ control symbol next action, program.code control symbol = some (next,action) →
      code (label control) symbol = some (label next,action))
    (steps : Nat) {first last : Machine.Config program}
    (success : run (Machine.step program) steps first = some last) :
    run (step code) steps ⟨label first.control,first.tape⟩ = some ⟨label last.control,last.tape⟩ := by
  induction steps generalizing first with
  | zero => have equal := Option.some.inj success; subst last; rfl
  | succ steps ih =>
      cases transition : Machine.step program first with
      | none => simp only [run, transition, Option.bind_none] at success; contradiction
      | some middle =>
          have tail : run (Machine.step program) steps middle = some last := by
            simpa only [run, transition, Option.bind_some] using success
          rw [run, embed_step code program label instructions transition, Option.bind_some]
          exact ih tail
end Counting.Machine.FiniteControl
end
section
namespace Counting.Machine.StackShift
def symbolCode : Symbol → Fin 5
  | .blank => 0 | .zero => 1 | .one => 2 | .separator => 3 | .mark => 4
def codeSymbol : Nat → Symbol
  | 0 => .blank | 1 => .zero | 2 => .one | 3 => .separator | _ => .mark
def carryState (symbol : Symbol) : Fin 10 := ⟨(symbolCode symbol).val, by have := (symbolCode symbol).isLt; omega⟩
def moveState (symbol : Symbol) : Fin 10 := ⟨(symbolCode symbol).val+5, by have := (symbolCode symbol).isLt; omega⟩
def insertionProgram : Program where
  states := 9
  code state symbol :=
    if state.val < 5 then
      if state.val = 0 ∧ symbol = .blank then none
      else some (moveState symbol, .write (codeSymbol state.val))
    else some (⟨state.val-5, by have := state.isLt; omega⟩, .move .right)
  accept state := state == 0
def insertionStart (carry : Symbol) (left suffix : List Symbol) : Config insertionProgram :=
  ⟨carryState carry, ⟨left, suffix.headD .blank, suffix.tail⟩⟩
def insertionEnd (carry : Symbol) (left suffix : List Symbol) : Config insertionProgram :=
  ⟨0, ⟨suffix.reverse ++ carry::left, .blank, []⟩⟩
theorem insertion_run (carry : Symbol) (nonblank : carry ≠ .blank) (left suffix : List Symbol)
    (symbols : ∀ symbol ∈ suffix, symbol ≠ .blank) :
    run (step insertionProgram) (2*(suffix.length+1)) (insertionStart carry left suffix) =
      some (insertionEnd carry left suffix) := by
  induction suffix generalizing carry left with
  | nil => cases carry <;> first | contradiction | rfl
  | cons symbol suffix ih =>
      have present : symbol ≠ .blank := symbols symbol List.mem_cons_self
      have rest : ∀ value ∈ suffix, value ≠ .blank := fun value member => symbols value (List.mem_cons_of_mem symbol member)
      have time : 2*((symbol::suffix).length+1) = 2+2*(suffix.length+1) := by simp only [List.length_cons]; omega
      rw [time, run_add]
      have first : run (step insertionProgram) 2 (insertionStart carry left (symbol::suffix)) =
          some (insertionStart symbol (carry::left) suffix) := by
        cases carry <;> cases symbol <;> first | contradiction | rfl
      rw [first, Option.bind_some, ih symbol present (carry::left) rest]
      simp only [insertionEnd, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem insertion_halted (carry : Symbol) (left suffix : List Symbol) :
    step insertionProgram (insertionEnd carry left suffix) = none := rfl
theorem insert_bit_run (bit : Bool) (left suffix : List Symbol)
    (symbols : ∀ symbol ∈ suffix, symbol ≠ .blank) :
    run (step insertionProgram) (2*(suffix.length+1)) (insertionStart (bitSymbol bit) left suffix) =
      some (insertionEnd (bitSymbol bit) left suffix) :=
  insertion_run (bitSymbol bit) (bitSymbol_ne_blank bit) left suffix symbols
end Counting.Machine.StackShift
end
section
namespace Counting.Machine.StackShift
def deletionCarryState (symbol : Symbol) : Fin 10 :=
  ⟨(symbolCode symbol).val+2, by have := (symbolCode symbol).isLt; omega⟩
def deletionProgram : Program where
  states := 9
  code state symbol := match state.val with
    | 0 => some (1, .move .right)
    | 1 => some (deletionCarryState symbol, .move .left)
    | 2 => some (8, .write .blank)
    | 3 => some (7, .write .zero)
    | 4 => some (7, .write .one)
    | 5 => some (7, .write .separator)
    | 6 => some (7, .write .mark)
    | 7 => some (0, .move .right)
    | 8 => some (9, .move .right)
    | _ => none
  accept state := state == 9
def deletionStart (removed : Symbol) (left suffix : List Symbol) : Config deletionProgram :=
  ⟨0, ⟨left, removed, suffix⟩⟩
def deletionEnd (left suffix : List Symbol) : Config deletionProgram :=
  ⟨9, ⟨.blank :: (suffix.reverse ++ left), .blank, []⟩⟩
theorem deletion_run (removed : Symbol) (left suffix : List Symbol)
    (symbols : ∀ symbol ∈ suffix, symbol ≠ .blank) :
    run (step deletionProgram) (4*(suffix.length+1)) (deletionStart removed left suffix) =
      some (deletionEnd left suffix) := by
  induction suffix generalizing removed left with
  | nil => rfl
  | cons symbol suffix ih =>
      have present : symbol ≠ .blank := symbols symbol List.mem_cons_self
      have rest : ∀ value ∈ suffix, value ≠ .blank := fun value member => symbols value (List.mem_cons_of_mem symbol member)
      have time : 4*((symbol::suffix).length+1) = 4+4*(suffix.length+1) := by simp only [List.length_cons]; omega
      rw [time, run_add]
      have first : run (step deletionProgram) 4 (deletionStart removed left (symbol::suffix)) =
          some (deletionStart symbol (symbol::left) suffix) := by
        cases symbol <;> first | contradiction | rfl
      rw [first, Option.bind_some, ih symbol (symbol::left) rest]
      simp only [deletionEnd, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem deletion_halted (left suffix : List Symbol) :
    step deletionProgram (deletionEnd left suffix) = none := rfl
end Counting.Machine.StackShift
end
section
namespace Counting.Machine.StackScan
def scanProgram (registers : Nat) : Program where
  states := registers
  code state symbol :=
    if state.val ≤ 1 then none else
      some ((if symbol = .separator then
        ⟨state.val-1, by have := state.isLt; omega⟩ else state), .move .right)
  accept state := state == 1
def scanAt (registers : Nat) (state : Fin (registers+1)) (left data : List Symbol) :
    Config (scanProgram registers) := ⟨state, ⟨left, data.headD .blank, data.tail⟩⟩
theorem scan_plain (registers : Nat) (state : Fin (registers+1)) (active : 1 < state.val)
    (left plain suffix : List Symbol) (symbols : ∀ symbol ∈ plain, symbol ≠ .separator) :
    run (step (scanProgram registers)) plain.length (scanAt registers state left (plain++suffix)) =
      some (scanAt registers state (plain.reverse++left) suffix) := by
  induction plain generalizing left with
  | nil => rfl
  | cons symbol plain ih =>
      have notSeparator := symbols symbol List.mem_cons_self
      have after : step (scanProgram registers) (scanAt registers state left ((symbol::plain)++suffix)) =
          some (scanAt registers state (symbol::left) (plain++suffix)) := by
        simp only [step, scanProgram, Nat.not_le.mpr active, if_false, notSeparator, Option.map_some,
          scanAt, List.cons_append, List.headD_cons, List.tail_cons, Tape.move]
      rw [List.length_cons, run, after, Option.bind_some,
        ih (symbol::left) (fun value member => symbols value (List.mem_cons_of_mem symbol member))]
      simp only [scanAt, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem scan_blocks_run (registers : Nat) (blocks : List (List Bool))
    (bounded : blocks.length < registers) (left suffix : List Symbol) :
    run (step (scanProgram registers)) (blocks.flatMap StackMachine.block).length
      (scanAt registers ⟨blocks.length+1, by omega⟩ left (blocks.flatMap StackMachine.block ++ suffix)) =
      some (scanAt registers ⟨1, by omega⟩ ((blocks.flatMap StackMachine.block).reverse++left) suffix) := by
  induction blocks generalizing left with
  | nil => rfl
  | cons bits blocks ih =>
      let state : Fin (registers+1) := ⟨(bits::blocks).length+1, by omega⟩
      have active : 1 < state.val := by dsimp [state]; omega
      have noSeparators : ∀ symbol ∈ bits.map bitSymbol, symbol ≠ .separator := by
        intro symbol member
        obtain ⟨bit, _, rfl⟩ := List.mem_map.mp member
        cases bit <;> decide
      have first := scan_plain registers state active left (bits.map bitSymbol)
        (.separator :: (blocks.flatMap StackMachine.block ++ suffix)) noSeparators
      have crossing : step (scanProgram registers)
          (scanAt registers state ((bits.map bitSymbol).reverse++left)
            (.separator :: (blocks.flatMap StackMachine.block ++ suffix))) =
          some (scanAt registers ⟨blocks.length+1, by simp only [List.length_cons] at bounded; omega⟩
            (.separator :: ((bits.map bitSymbol).reverse++left))
            (blocks.flatMap StackMachine.block ++ suffix)) := by
        simp only [step, scanProgram, scanAt, state, List.length_cons, Nat.add_sub_cancel,
          List.headD_cons, List.tail_cons, Tape.move]
        rfl
      have time : ((bits::blocks).flatMap StackMachine.block).length =
          (bits.map bitSymbol).length + (1+(blocks.flatMap StackMachine.block).length) := by
        simp [StackMachine.block]
        omega
      rw [time, run_add]
      simp only [List.flatMap_cons, StackMachine.block, List.append_assoc, List.singleton_append]
      change (run (step (scanProgram registers)) (bits.map bitSymbol).length
        (scanAt registers state left ((bits.map bitSymbol)++
          (.separator :: (blocks.flatMap StackMachine.block ++ suffix))))).bind _ = _
      rw [first, Option.bind_some, Nat.one_add, run, crossing, Option.bind_some,
        ih (by simp only [List.length_cons] at bounded; omega)
          (.separator :: ((bits.map bitSymbol).reverse++left))]
      simp [scanAt, List.reverse_append, List.append_assoc]
theorem scan_halted (registers : Nat) (positive : 0 < registers) (left data : List Symbol) :
    step (scanProgram registers) (scanAt registers ⟨1, by omega⟩ left data) = none := rfl
def returnProgram : Program where
  states := 0
  code _ symbol := if symbol = .mark then none else some (0, .move .left)
  accept _ := true
def returnAt (left : List Symbol) (head : Symbol) (right : List Symbol) : Config returnProgram :=
  ⟨0, ⟨left,head,right⟩⟩
theorem return_run (left : List Symbol) (head : Symbol) (right : List Symbol)
    (symbols : ∀ symbol ∈ left, symbol ≠ .mark) (current : head ≠ .mark) :
    run (step returnProgram) (left.length+1) (returnAt (left++[.mark]) head right) =
      some (returnAt [] .mark (left.reverse++head::right)) := by
  induction left generalizing head right with
  | nil =>
      simp only [List.length_nil, List.nil_append, run, step, returnProgram,
        returnAt, current, if_false, Option.map_some, Tape.move, List.tail_cons, List.headD_cons,
        Option.bind_some]
      rfl
  | cons symbol left ih =>
      have notMark := symbols symbol List.mem_cons_self
      have next : step returnProgram (returnAt ((symbol::left)++[.mark]) head right) =
          some (returnAt (left++[.mark]) symbol (head::right)) := by
        simp only [step, returnProgram, returnAt, current, if_false, Option.map_some, Tape.move,
          List.cons_append, List.tail_cons, List.headD_cons]
        rfl
      rw [List.length_cons, Nat.add_right_comm _ 1 1, run, next, Option.bind_some,
        ih symbol (head::right) (fun value member => symbols value (List.mem_cons_of_mem symbol member)) notMark]
      simp only [returnAt, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem return_content (content : List Symbol)
    (symbols : ∀ symbol ∈ content, symbol ≠ .mark) :
    run (step returnProgram) (content.length+1) (returnAt (content.reverse++[.mark]) .blank []) =
      some (returnAt [] .mark (content++[.blank])) := by
  simpa only [List.length_reverse, List.reverse_reverse] using
    return_run content.reverse .blank [] (by simpa only [List.mem_reverse] using symbols) (by decide)
theorem return_halted (right : List Symbol) : step returnProgram (returnAt [] .mark right) = none := rfl
end Counting.Machine.StackScan
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
abbrev Registers (program : StackMachine.Program) := program.extraRegisters+2
abbrev State (program : StackMachine.Program) :=
  StackMachine.Control program ⊕
    ((StackMachine.Control program × Fin (Registers program+1)) ⊕
      ((StackMachine.Control program × Fin 10) ⊕
        ((StackMachine.Control program × Fin 10) ⊕ StackMachine.Control program)))
def entry {program : StackMachine.Program} (control : StackMachine.Control program) : State program := .inl control
def scan {program : StackMachine.Program} (control : StackMachine.Control program)
    (counter : Fin (Registers program+1)) : State program := .inr (.inl (control,counter))
def insert {program : StackMachine.Program} (control : StackMachine.Control program)
    (phase : Fin 10) : State program := .inr (.inr (.inl (control,phase)))
def delete {program : StackMachine.Program} (control : StackMachine.Control program)
    (phase : Fin 10) : State program := .inr (.inr (.inr (.inl (control,phase))))
def returning {program : StackMachine.Program} (control : StackMachine.Control program) : State program :=
  .inr (.inr (.inr (.inr control)))
def cardinal (program : StackMachine.Program) : Nat :=
  (program.states+1) + ((program.states+1)*(Registers program+1) +
    ((program.states+1)*10 + ((program.states+1)*10+(program.states+1))))
def stateEquiv (program : StackMachine.Program) : State program ≃ Fin (cardinal program) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv
def encode (program : StackMachine.Program) : State program ≃ Fin (cardinal program-1+1) :=
  (stateEquiv program).trans (finCongr (by dsimp [cardinal]; omega))
def code (program : StackMachine.Program) : State program → Symbol → Option (State program × Turing.TM0.Stmt Symbol)
  | .inl control, symbol =>
      match program.code control with
      | .halt => none
      | .jump next => some (entry next, .write symbol)
      | .push register _ _ | .pop register _ _ _ =>
          some (scan control ⟨register.val+1, by have := register.isLt; dsimp [Registers]; omega⟩, .move .right)
  | .inr (.inl (control,counter)), symbol =>
      match (StackScan.scanProgram (Registers program)).code counter symbol with
      | some (next,action) => some (scan control next,action)
      | none =>
          match program.code control with
          | .halt => none
          | .jump next => some (returning next, .write symbol)
          | .push _ bit next => some (insert next (StackShift.carryState (bitSymbol bit)), .write symbol)
          | .pop _ empty zero one =>
              if symbol = .separator then some (returning empty, .write symbol)
              else some (delete (if symbol = .one then one else zero) 0, .write symbol)
  | .inr (.inr (.inl (control,phase))), symbol =>
      match StackShift.insertionProgram.code phase symbol with
      | some (next,action) => some (insert control next,action)
      | none => some (returning control, .write symbol)
  | .inr (.inr (.inr (.inl (control,phase)))), symbol =>
      match StackShift.deletionProgram.code phase symbol with
      | some (next,action) => some (delete control next,action)
      | none => some (returning control, .write symbol)
  | .inr (.inr (.inr (.inr control))), symbol =>
      match StackScan.returnProgram.code 0 symbol with
      | some (_,action) => some (returning control,action)
      | none => some (entry control, .write symbol)
def machine (program : StackMachine.Program) : Machine.Program :=
  FiniteControl.compile (encode program) (code program) (fun _ => true)
abbrev Configuration (program : StackMachine.Program) := FiniteControl.Config (State program)
abbrev transition (program : StackMachine.Program) := FiniteControl.step (code program)
def atEntry {program : StackMachine.Program} (config : StackMachine.Config program) : Configuration program :=
  ⟨entry config.control, Tape.ofWord config.encoded⟩
theorem scan_instruction (program : StackMachine.Program) (control : StackMachine.Control program)
    (counter next : Machine.Control (StackScan.scanProgram (Registers program)))
    (symbol : Symbol) (action : Turing.TM0.Stmt Symbol)
    (instruction : (StackScan.scanProgram (Registers program)).code counter symbol = some (next,action)) :
    code program (scan control counter) symbol = some (scan control next,action) := by
  simp only [code, scan, instruction]
theorem insert_instruction (program : StackMachine.Program) (control : StackMachine.Control program)
    (phase next : Machine.Control StackShift.insertionProgram) (symbol : Symbol) (action : Turing.TM0.Stmt Symbol)
    (instruction : StackShift.insertionProgram.code phase symbol = some (next,action)) :
    code program (insert control phase) symbol = some (insert control next,action) := by
  simp only [code, insert, instruction]
theorem delete_instruction (program : StackMachine.Program) (control : StackMachine.Control program)
    (phase next : Machine.Control StackShift.deletionProgram) (symbol : Symbol) (action : Turing.TM0.Stmt Symbol)
    (instruction : StackShift.deletionProgram.code phase symbol = some (next,action)) :
    code program (delete control phase) symbol = some (delete control next,action) := by
  simp only [code, delete, instruction]
theorem return_instruction (program : StackMachine.Program) (control : StackMachine.Control program)
    (phase next : Machine.Control StackScan.returnProgram) (symbol : Symbol) (action : Turing.TM0.Stmt Symbol)
    (instruction : StackScan.returnProgram.code phase symbol = some (next,action)) :
    code program (returning control) symbol = some (returning control,action) := by
  have phase_zero : phase = 0 := by
    apply Fin.ext
    have bounded := phase.isLt
    change phase.val < 1 at bounded
    change phase.val = 0
    omega
  simp only [phase_zero] at instruction
  simp only [code, returning, instruction]
theorem compiled_run (program : StackMachine.Program) (steps : Nat) (source : Configuration program) :
    Machine.run (Machine.step (machine program)) steps
      (FiniteControl.config (encode program) (code program) (fun _ => true) source) =
    (Machine.run (transition program) steps source).map
      (FiniteControl.config (encode program) (code program) (fun _ => true)) :=
  FiniteControl.run_compile _ _ _ _ _
theorem entry_halted {program : StackMachine.Program} (config : StackMachine.Config program)
    (halted : StackMachine.step program config = none) : transition program (atEntry config) = none := by
  cases instruction : program.code config.control <;>
    simp_all [StackMachine.step, transition, FiniteControl.step, atEntry, entry, code]
  split at halted <;> contradiction
end Counting.StackMachine.Compiler
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
def oneCounter (program : StackMachine.Program) : Fin (Registers program+1) :=
  ⟨1, by dsimp [Registers]; omega⟩
def atRegister {program : StackMachine.Program} (config : StackMachine.Config program)
    (register : Register program) : Configuration program :=
  ⟨scan config.control (oneCounter program), ⟨(before config.store register).reverse++[.mark],
    (block (config.store register)++after config.store register).headD .blank,
    (block (config.store register)++after config.store register).tail⟩⟩
theorem to_register {program : StackMachine.Program} (config : StackMachine.Config program)
    (register : Register program)
    (start : code program (entry config.control) .mark =
      some (scan config.control ⟨register.val+1, by have := register.isLt; dsimp [Registers]; omega⟩, .move .right)) :
    run (transition program) ((before config.store register).length+1) (atEntry config) =
      some (atRegister config register) := by
  have taken : ((stores config.store).take register.val).length = register.val := by
    rw [List.length_take, stores_length, Nat.min_eq_left (Nat.le_of_lt register.isLt)]
  have bounded : ((stores config.store).take register.val).length < Registers program := by
    rw [taken]
    exact register.isLt
  have scanned := FiniteControl.embed_run (code program) (StackScan.scanProgram (Registers program))
    (scan config.control) (fun counter symbol next action => scan_instruction program config.control counter next symbol action)
    _ (StackScan.scan_blocks_run (Registers program) ((stores config.store).take register.val)
      bounded [.mark] (block (config.store register)++after config.store register))
  have first : transition program (atEntry config) =
      some ⟨scan config.control ⟨register.val+1, by have := register.isLt; dsimp [Registers]; omega⟩,
        ⟨[.mark], (before config.store register++block (config.store register)++after config.store register).headD .blank,
          (before config.store register++block (config.store register)++after config.store register).tail⟩⟩ := by
    simp only [atEntry, encoded_split config register, Tape.ofWord, List.headD_cons, List.tail_cons,
      transition, FiniteControl.step, start, Option.map_some, Tape.move]
  rw [run, first, Option.bind_some]
  simpa only [StackScan.scanAt, taken, before, List.append_assoc, atRegister, oneCounter] using scanned
theorem return_finish (program : StackMachine.Program) (control : StackMachine.Control program)
    (left : List Symbol) (head : Symbol) (right : List Symbol)
    (symbols : ∀ symbol ∈ left, symbol ≠ .mark) (current : head ≠ .mark) :
    run (transition program) (left.length+2)
      ⟨returning control, ⟨left++[.mark],head,right⟩⟩ =
      some ⟨entry control, ⟨[],.mark,left.reverse++head::right⟩⟩ := by
  have returned := FiniteControl.embed_run (code program) StackScan.returnProgram
    (fun _ => returning control) (fun phase symbol next action => return_instruction program control phase next symbol action)
    _ (StackScan.return_run left head right symbols current)
  dsimp only [StackScan.returnAt] at returned
  have last : transition program ⟨returning control, ⟨[],.mark,left.reverse++head::right⟩⟩ =
      some ⟨entry control, ⟨[],.mark,left.reverse++head::right⟩⟩ := rfl
  rw [show left.length+2 = (left.length+1)+1 by omega, run_add]
  change (run (transition program) (left.length+1) _).bind _ = _
  rw [returned, Option.bind_some]
  exact last
theorem return_content_finish (program : StackMachine.Program) (control : StackMachine.Control program)
    (content : List Symbol) (symbols : ∀ symbol ∈ content, symbol ≠ .mark) :
    run (transition program) (content.length+2)
      ⟨returning control, ⟨content.reverse++[.mark],.blank,[]⟩⟩ =
      some ⟨entry control, ⟨[],.mark,content++[.blank]⟩⟩ := by
  simpa only [List.length_reverse, List.reverse_reverse] using
    return_finish program control content.reverse .blank []
      (by simpa only [List.mem_reverse] using symbols) (by decide)
end Counting.StackMachine.Compiler
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
def paddedEntry {program : StackMachine.Program} (config : StackMachine.Config program) (padding : Nat) :
    Configuration program :=
  ⟨entry config.control, ⟨[], .mark, config.encoded.tail ++ List.replicate padding .blank⟩⟩
theorem paddedEntry_tape {program : StackMachine.Program} (config : StackMachine.Config program)
    (padding : Nat) : (paddedEntry config padding).tape.denotes = (atEntry config).tape.denotes := by
  have same : Turing.ListBlank.mk (config.encoded.tail ++ List.replicate padding .blank) =
      Turing.ListBlank.mk config.encoded.tail := by
    symm
    apply Quotient.sound
    exact Or.inl ⟨padding,rfl⟩
  simp only [paddedEntry, atEntry, StackMachine.Config.encoded, Tape.ofWord, List.headD_cons,
    List.tail_cons, Tape.denotes] at same ⊢
  rw [same]
theorem push_run {program : StackMachine.Program} (config : StackMachine.Config program)
    (register : Register program) (bit : Bool) (next : StackMachine.Control program)
    (instruction : program.code config.control = .push register bit next) :
    let initialPart := before config.store register
    let suffix := block (config.store register)++after config.store register
    let content := initialPart++bitSymbol bit::suffix
    run (transition program)
      (initialPart.length+1 + (1 + (2*(suffix.length+1) + (1+(content.length+2)))))
      (atEntry config) =
      some (paddedEntry (⟨next, Function.update config.store register (bit::config.store register)⟩ : StackMachine.Config program) 1) := by
  dsimp only
  let initialPart := before config.store register
  let suffix := block (config.store register)++after config.store register
  let content := initialPart++bitSymbol bit::suffix
  change run (transition program) (initialPart.length+1 + (1 + (2*(suffix.length+1) + (1+(content.length+2)))))
    (atEntry config) = _
  have scanned := to_register config register (by simp only [code,entry,instruction])
  have launch : transition program (atRegister config register) =
      some ⟨insert next (StackShift.carryState (bitSymbol bit)),
        (StackShift.insertionStart (bitSymbol bit) (initialPart.reverse++[.mark]) suffix).tape⟩ := by
    simp only [transition, FiniteControl.step, atRegister, code, scan, oneCounter,
      StackScan.scanProgram, Nat.le_refl, if_pos, instruction, Option.map_some]
    rfl
  dsimp only [StackShift.insertionStart] at launch
  have nonblank : ∀ symbol ∈ suffix, symbol ≠ .blank := by
    intro symbol member
    rcases List.mem_append.mp member with member | member
    · exact block_ne_blank _ symbol member
    · exact blocks_ne_blank _ symbol member
  have inserted := FiniteControl.embed_run (code program) StackShift.insertionProgram
    (insert next) (fun phase symbol target action => insert_instruction program next phase target symbol action)
    _ (StackShift.insert_bit_run bit (initialPart.reverse++[.mark]) suffix nonblank)
  dsimp only [StackShift.insertionStart, StackShift.insertionEnd] at inserted
  have rewind : transition program
      ⟨insert next 0, ⟨suffix.reverse++bitSymbol bit::(initialPart.reverse++[.mark]),.blank,[]⟩⟩ =
      some ⟨returning next, ⟨content.reverse++[.mark],.blank,[]⟩⟩ := by
    change some (⟨returning next,
      ⟨suffix.reverse++bitSymbol bit::(initialPart.reverse++[.mark]),.blank,[]⟩⟩ : Configuration program) = _
    congr 3
    simp [content, List.reverse_append, List.append_assoc]
  have noMark : ∀ symbol ∈ content, symbol ≠ .mark := by
    intro symbol member
    rcases List.mem_append.mp member with member | member
    · exact blocks_ne_mark _ symbol member
    · rcases List.mem_cons.mp member with rfl | member
      · cases bit <;> decide
      · rcases List.mem_append.mp member with member | member
        · exact block_ne_mark _ symbol member
        · exact blocks_ne_mark _ symbol member
  have returned := return_content_finish program next content noMark
  have final : (⟨entry next, ⟨[],.mark,content++[.blank]⟩⟩ : Configuration program) =
      paddedEntry (⟨next,Function.update config.store register (bit::config.store register)⟩ : StackMachine.Config program) 1 := by
    simp only [paddedEntry, encoded_update, block, List.map_cons, List.cons_append, List.tail_cons,
      List.replicate_succ, List.replicate_zero]
    simp only [content, initialPart, suffix, block, List.append_assoc, List.cons_append]
  rw [run_add, scanned, Option.bind_some, Nat.one_add, run, launch, Option.bind_some,
    run_add, inserted, Option.bind_some, Nat.one_add, run]
  change (transition program ⟨insert next 0,
    ⟨suffix.reverse++bitSymbol bit::(initialPart.reverse++[.mark]),.blank,[]⟩⟩).bind _ = _
  rw [rewind, Option.bind_some, returned, final]
end Counting.StackMachine.Compiler
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
theorem pop_empty_run {program : StackMachine.Program} (config : StackMachine.Config program)
    (register : Register program) (empty zero one : StackMachine.Control program)
    (instruction : program.code config.control = .pop register empty zero one)
    (contents : config.store register = []) :
    run (transition program) ((before config.store register).length+1 +
      (1+((before config.store register).length+2))) (atEntry config) =
      some (paddedEntry ({config with control := empty}) 0) := by
  let initialPart := before config.store register
  let suffix := after config.store register
  have scanned := to_register config register (by simp only [code,entry,instruction])
  have launch : transition program (atRegister config register) =
      some ⟨returning empty, ⟨initialPart.reverse++[.mark],.separator,suffix⟩⟩ := by
    simp only [transition, FiniteControl.step, atRegister, contents, block, List.map_nil, List.nil_append,
      List.singleton_append, List.headD_cons, List.tail_cons, code, scan, oneCounter,
      StackScan.scanProgram, Nat.le_refl, if_pos, instruction, Option.map_some, Tape.write]
    rfl
  have noMark : ∀ symbol ∈ initialPart.reverse, symbol ≠ .mark := by
    simpa only [List.mem_reverse, initialPart, before] using blocks_ne_mark ((stores config.store).take register.val)
  have returned := return_finish program empty initialPart.reverse .separator suffix noMark (by decide)
  simp only [List.length_reverse, List.reverse_reverse] at returned
  have final : (⟨entry empty,⟨[],.mark,initialPart++ .separator::suffix⟩⟩ : Configuration program) =
      paddedEntry ({config with control := empty}) 0 := by
    have same : ({config with control := empty} : StackMachine.Config program).encoded = config.encoded := rfl
    simp only [paddedEntry, same, encoded_split config register, contents, block, List.map_nil,
      List.nil_append, List.tail_cons, List.replicate_zero, List.append_nil]
    simp only [initialPart, suffix, List.append_assoc, List.singleton_append]
  rw [run_add, scanned, Option.bind_some, Nat.one_add, run, launch, Option.bind_some, returned, final]
theorem pop_bit_run {program : StackMachine.Program} (config : StackMachine.Config program)
    (register : Register program) (empty zero one : StackMachine.Control program)
    (bit : Bool) (rest : List Bool)
    (instruction : program.code config.control = .pop register empty zero one)
    (contents : config.store register = bit::rest) :
    let initialPart := before config.store register
    let suffix := block rest++after config.store register
    let content := initialPart++suffix
    run (transition program)
      (initialPart.length+1 + (1 + (4*(suffix.length+1) + (1+((content++[Symbol.blank]).length+2)))))
      (atEntry config) =
      some (paddedEntry (⟨if bit then one else zero, Function.update config.store register rest⟩ : StackMachine.Config program) 2) := by
  dsimp only
  let initialPart := before config.store register
  let suffix := block rest++after config.store register
  let content := initialPart++suffix
  let next := if bit then one else zero
  change run (transition program) (initialPart.length+1 +
    (1 + (4*(suffix.length+1) + (1+((content++[Symbol.blank]).length+2))))) (atEntry config) = _
  have scanned := to_register config register (by simp only [code,entry,instruction])
  have launch : transition program (atRegister config register) =
      some ⟨delete next 0,⟨initialPart.reverse++[.mark],bitSymbol bit,suffix⟩⟩ := by
    cases bit <;>
      simp [transition, FiniteControl.step, atRegister, contents, block, code, scan, oneCounter,
        StackScan.scanProgram, instruction, bitSymbol, Tape.write, next, initialPart, suffix]
  have nonblank : ∀ symbol ∈ suffix, symbol ≠ Symbol.blank := by
    intro symbol member
    rcases List.mem_append.mp member with member | member
    · exact block_ne_blank _ symbol member
    · exact blocks_ne_blank _ symbol member
  have deleted := FiniteControl.embed_run (code program) StackShift.deletionProgram
    (delete next) (fun phase symbol target action => delete_instruction program next phase target symbol action)
    _ (StackShift.deletion_run (bitSymbol bit) (initialPart.reverse++[.mark]) suffix nonblank)
  dsimp only [StackShift.deletionStart, StackShift.deletionEnd] at deleted
  have deleted' : run (transition program) (4*(suffix.length+1))
      (⟨delete next 0,⟨initialPart.reverse++[.mark],bitSymbol bit,suffix⟩⟩ : Configuration program) =
      some ⟨delete next 9,⟨Symbol.blank::(suffix.reverse++(initialPart.reverse++[.mark])),Symbol.blank,[]⟩⟩ := deleted
  have rewind : transition program
      ⟨delete next 9, ⟨Symbol.blank::(suffix.reverse++(initialPart.reverse++[.mark])),Symbol.blank,[]⟩⟩ =
      some ⟨returning next, ⟨(content++[Symbol.blank]).reverse++[.mark],Symbol.blank,[]⟩⟩ := by
    change some (⟨returning next,
      ⟨Symbol.blank::(suffix.reverse++(initialPart.reverse++[.mark])),Symbol.blank,[]⟩⟩ : Configuration program) = _
    congr 3
    simp [content, List.reverse_append, List.append_assoc]
  have noMark : ∀ symbol ∈ content++[Symbol.blank], symbol ≠ .mark := by
    intro symbol member
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · exact blocks_ne_mark _ symbol member
      · rcases List.mem_append.mp member with member | member
        · exact block_ne_mark _ symbol member
        · exact blocks_ne_mark _ symbol member
    · have equal := List.mem_singleton.mp member
      subst symbol
      decide
  have returned := return_content_finish program next (content++[Symbol.blank]) noMark
  have final : (⟨entry next, ⟨[],.mark,(content++[Symbol.blank])++[Symbol.blank]⟩⟩ : Configuration program) =
      paddedEntry (⟨next, Function.update config.store register rest⟩ : StackMachine.Config program) 2 := by
    simp only [paddedEntry, encoded_update, List.tail_cons, List.replicate_succ, List.replicate_zero]
    simp only [content, initialPart, suffix, List.append_assoc, List.singleton_append]
  rw [run_add, scanned, Option.bind_some, Nat.one_add, run, launch, Option.bind_some,
    run_add, deleted', Option.bind_some, Nat.one_add, run]
  change (transition program ⟨delete next 9,
    ⟨Symbol.blank::(suffix.reverse++(initialPart.reverse++[.mark])),Symbol.blank,[]⟩⟩).bind _ = _
  rw [rewind, Option.bind_some, returned, final]
end Counting.StackMachine.Compiler
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
theorem instruction_run {program : StackMachine.Program} (first last : StackMachine.Config program)
    (success : StackMachine.step program first = some last) :
    ∃ steps padding, steps ≤ 10*(first.encoded.length+1) ∧
      run (transition program) steps (atEntry first) = some (paddedEntry last padding) := by
  unfold StackMachine.step at success
  cases instruction : program.code first.control with
  | halt => simp [instruction] at success
  | jump next =>
      simp only [instruction, Option.some.injEq] at success
      subst last
      refine ⟨1,0,by omega,?_⟩
      simp only [run, transition, FiniteControl.step, atEntry, entry, code, instruction,
        Option.map_some, Option.bind_some, paddedEntry, StackMachine.Config.encoded,
        Tape.ofWord, List.headD_cons, List.tail_cons, List.replicate_zero, List.append_nil, Tape.write]
  | push register bit next =>
      simp only [instruction, Option.some.injEq] at success
      subst last
      refine ⟨_,1,?_,push_run first register bit next instruction⟩
      have size := split_length_bound first register
      simp only [List.length_append, List.length_cons] at size ⊢
      omega
  | pop register empty zero one =>
      cases contents : first.store register with
      | nil =>
          simp only [instruction, contents, Option.some.injEq] at success
          subst last
          refine ⟨_,0,?_,pop_empty_run first register empty zero one instruction contents⟩
          have size := split_length_bound first register
          omega
      | cons bit rest =>
          simp only [instruction, contents, Option.some.injEq] at success
          subst last
          refine ⟨_,2,?_,pop_bit_run first register empty zero one bit rest instruction contents⟩
          have size := split_length_bound first register
          simp only [contents, block_length, List.length_cons, List.length_append, List.length_nil] at size ⊢
          omega
def physical {program : StackMachine.Program} (config : StackMachine.Config program) : Machine.Config (machine program) :=
  FiniteControl.config (encode program) (code program) (fun _ => true) (atEntry config)
theorem physical_step {program : StackMachine.Program} (first last : StackMachine.Config program)
    (success : StackMachine.step program first = some last) :
    ∃ steps output, steps ≤ 10*(first.encoded.length+1) ∧
      run (Machine.step (machine program)) steps (physical first) = some output ∧
      output.denotes = (physical last).denotes := by
  obtain ⟨steps,padding,bounded,executed⟩ := instruction_run first last success
  refine ⟨steps,FiniteControl.config (encode program) (code program) (fun _ => true) (paddedEntry last padding),
    bounded,?_,?_⟩
  · rw [physical, compiled_run, executed]
    rfl
  · change (⟨(encode program) (entry last.control), (paddedEntry last padding).tape.denotes⟩ :
      Turing.TM0.Cfg Symbol (Machine.Control (machine program))) =
      ⟨(encode program) (entry last.control), (atEntry last).tape.denotes⟩
    rw [paddedEntry_tape]
theorem physical_step_transport {program : StackMachine.Program} (first last : StackMachine.Config program)
    (source : Machine.Config (machine program)) (same : source.denotes = (physical first).denotes)
    (success : StackMachine.step program first = some last) :
    ∃ steps output, steps ≤ 10*(first.encoded.length+1) ∧
      run (Machine.step (machine program)) steps source = some output ∧
      output.denotes = (physical last).denotes := by
  obtain ⟨steps,output,bounded,executed,final⟩ := physical_step first last success
  obtain ⟨result,ran,tape⟩ := run_transport (machine program) steps (physical first) source output same.symm executed
  exact ⟨steps,result,bounded,ran,tape.trans final⟩
theorem physical_run {program : StackMachine.Program} (first last : StackMachine.Config program)
    (source : Machine.Config (machine program)) (same : source.denotes = (physical first).denotes)
    (steps : Nat) (success : run (StackMachine.step program) steps first = some last) :
    ∃ time output, time ≤ 10*steps*(first.encoded.length+steps+1) ∧
      run (Machine.step (machine program)) time source = some output ∧
      output.denotes = (physical last).denotes := by
  induction steps generalizing first source with
  | zero =>
      have equal := Option.some.inj success
      subst last
      exact ⟨0,source,by omega,rfl,same⟩
  | succ steps ih =>
      cases transition : StackMachine.step program first with
      | none => simp only [run, transition, Option.bind_none] at success; contradiction
      | some middle =>
          have tail : run (StackMachine.step program) steps middle = some last := by
            simpa only [run, transition, Option.bind_some] using success
          obtain ⟨firstTime,next,firstBound,firstRun,nextTape⟩ := physical_step_transport first middle source same transition
          obtain ⟨restTime,output,restBound,restRun,finalTape⟩ := ih middle next nextTape tail
          have size : middle.encoded.length ≤ first.encoded.length+1 := by
            have bound := step_dataLength first middle transition
            simp only [encoded_length]
            omega
          refine ⟨firstTime+restTime,output,?_,?_,finalTape⟩
          · nlinarith
          · rw [run_add,firstRun,Option.bind_some,restRun]
theorem physical_halted {program : StackMachine.Program} (config : StackMachine.Config program)
    (halted : StackMachine.step program config = none) :
    Machine.step (machine program) (physical config) = none := by
  have simulated := FiniteControl.step_compile (encode program) (code program) (fun _ => true) (atEntry config)
  have stopped : FiniteControl.step (code program) (atEntry config) = none := entry_halted config halted
  rw [stopped] at simulated
  exact simulated
end Counting.StackMachine.Compiler
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
theorem encode_entry_zero (program : StackMachine.Program) : encode program (entry 0) = 0 := by
  apply Fin.ext
  try rfl
theorem initial_encoded (program : StackMachine.Program) (input : List Bool) :
    (StackMachine.initial program input).encoded =
      .mark :: (input.map bitSymbol ++ List.replicate (Registers program) .separator) := by
  unfold StackMachine.Config.encoded StackMachine.initial
  rw [List.finRange_succ]
  simp only [List.flatMap_cons, List.flatMap_map, Fin.succ_ne_zero, if_false, block,
    List.map_nil, List.nil_append, ite_true]
  have flat (values : List (Fin (program.extraRegisters+1))) :
      values.flatMap (fun _ => [Symbol.separator]) = List.replicate values.length Symbol.separator := by
    induction values with
    | nil => rfl
    | cons value values ih => simp only [List.flatMap_cons, ih, List.singleton_append,
        List.length_cons, List.replicate_succ]
  rw [flat]
  simp [Registers, List.append_assoc, List.replicate_succ]
theorem physical_initial (program : StackMachine.Program) (input : List Bool) :
    physical (StackMachine.initial program input) =
      (⟨0, Tape.ofWord (.mark :: (input.map bitSymbol ++ List.replicate (Registers program) .separator))⟩ :
        Machine.Config (machine program)) := by
  change (⟨encode program (entry 0), Tape.ofWord (StackMachine.initial program input).encoded⟩ :
    Machine.Config (machine program)) = _
  rw [encode_entry_zero, initial_encoded]
  try rfl
end Counting.StackMachine.Compiler
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine.StackBootstrap
def program (registers : Nat) : Program where
  states := 2*registers+4
  code state symbol :=
    if state.val = 0 then some (⟨1, by omega⟩, .move .left)
    else if state.val = 1 then some (⟨2, by omega⟩, .write .mark)
    else if state.val = 2 then some (⟨3, by omega⟩, .move .right)
    else if state.val = 3 then
      if symbol = .blank then some (⟨4, by omega⟩, .write .blank)
      else some (state, .move .right)
    else if inside : state.val < 2*registers+4 then
      some (⟨state.val+1, by omega⟩,
        if state.val % 2 = 0 then .write .separator else .move .right)
    else if symbol = .mark then none else some (state, .move .left)
  accept state := state.val == 2*registers+4
def bootAt (registers : Nat) (control : Control (program registers)) (left : List Symbol)
    (head : Symbol) (right : List Symbol) : Config (program registers) := ⟨control, ⟨left,head,right⟩⟩
def phase (registers count : Nat) (bound : count ≤ registers) : Control (program registers) :=
  ⟨4+2*count, by dsimp [program]; omega⟩
def finish (registers : Nat) : Control (program registers) := phase registers registers le_rfl
theorem setup_run (registers : Nat) (input : List Bool) :
    run (step (program registers)) 3 (initial (program registers) input) =
      some (bootAt registers ⟨3, by dsimp [program]; omega⟩ [.mark]
        ((input.map bitSymbol).headD .blank) (input.map bitSymbol).tail) := by
  rfl
theorem scan_run (registers : Nat) (input : List Bool) (left : List Symbol) :
    run (step (program registers)) (input.length+1)
      (bootAt registers ⟨3, by dsimp [program]; omega⟩ left
        ((input.map bitSymbol).headD .blank) (input.map bitSymbol).tail) =
      some (bootAt registers (phase registers 0 (Nat.zero_le _))
        (input.reverse.map bitSymbol++left) .blank []) := by
  induction input generalizing left with
  | nil => rfl
  | cons bit input ih =>
      have first : step (program registers)
          (bootAt registers ⟨3, by dsimp [program]; omega⟩ left
            (((bit::input).map bitSymbol).headD .blank) ((bit::input).map bitSymbol).tail) =
          some (bootAt registers ⟨3, by dsimp [program]; omega⟩ (bitSymbol bit::left)
            ((input.map bitSymbol).headD .blank) (input.map bitSymbol).tail) := by cases bit <;> rfl
      rw [List.length_cons, Nat.add_right_comm _ 1 1, run, first, Option.bind_some, ih]
      simp only [bootAt, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
theorem append_two (registers count : Nat) (within : count < registers) (left : List Symbol) :
    run (step (program registers)) 2
      (bootAt registers (phase registers count within.le) left .blank []) =
      some (bootAt registers (phase registers (count+1) (by omega)) (.separator::left) .blank []) := by
  have first : 4+2*count < 2*registers+4 := by omega
  have second : 4+2*count+1 < 2*registers+4 := by omega
  simp only [run, step, program, bootAt, phase]
  simp only [show ¬(4+2*count = 0) by omega, show ¬(4+2*count = 1) by omega,
    show ¬(4+2*count = 2) by omega, show ¬(4+2*count = 3) by omega, first, if_false, if_true, dif_pos,
    show (4+2*count)%2=0 by omega, Option.map_some, Option.bind_some, Tape.write]
  simp only [show ¬(4+2*count+1=0) by omega, show ¬(4+2*count+1=1) by omega,
    show ¬(4+2*count+1=2) by omega, show ¬(4+2*count+1=3) by omega, second, if_false, dif_pos,
    show ¬((4+2*count+1)%2=0) by omega, Option.map_some, Option.bind_some, Tape.move]
  congr 3
theorem append_run (registers count remaining : Nat) (total : count+remaining=registers)
    (left : List Symbol) :
    run (step (program registers)) (2*remaining)
      (bootAt registers (phase registers count (by omega)) left .blank []) =
      some (bootAt registers (finish registers) (List.replicate remaining .separator++left) .blank []) := by
  induction remaining generalizing count left with
  | zero =>
      have equal : count=registers := by omega
      subst count
      rfl
  | succ remaining ih =>
      rw [show 2*(remaining+1)=2+2*remaining by omega, run_add,
        append_two registers count (by omega) left, Option.bind_some,
        ih (count+1) (by omega) (.separator::left)]
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
def embedReturn (registers : Nat) (config : Config StackScan.returnProgram) : Config (program registers) :=
  ⟨finish registers, config.tape⟩
theorem return_simulates (registers : Nat) (config : Config StackScan.returnProgram) :
    (step StackScan.returnProgram config).map (embedReturn registers) =
      step (program registers) (embedReturn registers config) := by
  have q0 : ¬(4+2*registers=0) := by omega
  have q1 : ¬(4+2*registers=1) := by omega
  have q2 : ¬(4+2*registers=2) := by omega
  have q3 : ¬(4+2*registers=3) := by omega
  have last : ¬(4+2*registers<2*registers+4) := by omega
  simp only [step, StackScan.returnProgram, embedReturn, finish, phase, program,
    q0, q1, q2, q3, last, if_false, dite_false]
  by_cases mark : config.tape.head = .mark
  · simp only [mark, if_true, Option.map_none]
  · simp only [mark, if_false, Option.map_some, embedReturn, finish, phase]
    try rfl
theorem rewind_run (registers : Nat) (content : List Symbol)
    (symbols : ∀ symbol ∈ content, symbol ≠ .mark) :
    run (step (program registers)) (content.length+1)
      (bootAt registers (finish registers) (content.reverse++[.mark]) .blank []) =
      some (bootAt registers (finish registers) [] .mark (content++[.blank])) := by
  have sim := run_simulation (step StackScan.returnProgram) (step (program registers))
    (embedReturn registers) (return_simulates registers) (content.length+1)
      (StackScan.returnAt (content.reverse++[.mark]) .blank [])
  rw [StackScan.return_content content symbols, Option.map_some] at sim
  exact sim.symm
def output (registers : Nat) (input : List Bool) : Config (program registers) :=
  bootAt registers (finish registers) [] .mark
    ((input.map bitSymbol ++ List.replicate registers .separator)++[.blank])
theorem bootstrap_run (registers : Nat) (input : List Bool) :
    run (step (program registers)) (2*input.length+3*registers+5)
      (initial (program registers) input) = some (output registers input) := by
  have time : 2*input.length+3*registers+5 =
      3 + ((input.length+1)+(2*registers+(input.length+registers+1))) := by omega
  rw [time, run_add, setup_run, Option.bind_some, run_add, scan_run, Option.bind_some,
    run_add, append_run registers 0 registers (Nat.zero_add registers), Option.bind_some]
  let content := input.map bitSymbol ++ List.replicate registers .separator
  have represented : List.replicate registers .separator ++ (input.reverse.map bitSymbol ++ [.mark]) =
      content.reverse ++ [.mark] := by simp [content, List.reverse_append, List.reverse_replicate, List.map_reverse, List.append_assoc]
  rw [represented]
  have length : content.length = input.length+registers := by simp [content]
  rw [← length, rewind_run]
  · rfl
  · intro symbol member
    simp only [content, List.mem_append, List.mem_map, List.mem_replicate] at member
    rcases member with ⟨bit,_,rfl⟩ | ⟨_,rfl⟩
    · cases bit <;> decide
    · decide
theorem bootstrap_halted (registers : Nat) (input : List Bool) :
    step (program registers) (output registers input) = none := by
  have sim := return_simulates registers
    (StackScan.returnAt [] .mark ((input.map bitSymbol ++ List.replicate registers .separator)++[.blank]))
  rw [StackScan.return_halted, Option.map_none] at sim
  exact sim.symm
theorem trailing_blank (word : List Symbol) :
    Turing.ListBlank.mk (word++[Symbol.blank]) = Turing.ListBlank.mk word := by
  rw [← Turing.ListBlank.append_mk]
  have blank : Turing.ListBlank.mk [Symbol.blank] = Turing.ListBlank.mk ([] : List Symbol) := blank_list_denotes 1
  change Turing.ListBlank.append word (Turing.ListBlank.mk [.blank]) = _
  rw [blank, Turing.ListBlank.append_mk, List.append_nil]
theorem bootstrap_tape (registers : Nat) (input : List Bool) :
    (output registers input).tape.denotes =
      Turing.Tape.mk₁ (.mark :: (input.map bitSymbol ++ List.replicate registers .separator)) := by
  change (⟨.mark, Turing.ListBlank.mk [],
    Turing.ListBlank.mk ((input.map bitSymbol ++ List.replicate registers .separator)++[.blank])⟩ : Turing.Tape Symbol) =
    ⟨.mark, Turing.ListBlank.mk [], Turing.ListBlank.mk (input.map bitSymbol ++ List.replicate registers .separator)⟩
  rw [trailing_blank]
end Counting.Machine.StackBootstrap
end
section
namespace Counting.Machine
def firstControl (first second : Program) (control : Control first) :
    Fin (first.states + second.states + 2) := ⟨control.val, by have := control.isLt; omega⟩
def secondControl (first second : Program) (control : Control second) :
    Fin (first.states + second.states + 2) :=
  ⟨first.states + 1 + control.val, by have := control.isLt; omega⟩
def compose (first second : Program) : Program where
  states := first.states + second.states + 1
  code control symbol :=
    if inside : control.val < first.states + 1 then
      match first.code ⟨control.val, inside⟩ symbol with
      | none => some (secondControl first second 0, .write symbol)
      | some (next, action) => some (firstControl first second next, action)
    else
      (second.code ⟨control.val - (first.states + 1), by have := control.isLt; omega⟩ symbol).map
        (fun (next, action) => (secondControl first second next, action))
  accept control :=
    if inside : control.val < first.states + 1 then false
    else second.accept ⟨control.val - (first.states + 1), by have := control.isLt; omega⟩
def firstConfig (first second : Program) (config : Config first) : Config (compose first second) :=
  ⟨firstControl first second config.control, config.tape⟩
def secondConfig (first second : Program) (config : Config second) : Config (compose first second) :=
  ⟨secondControl first second config.control, config.tape⟩
theorem compose_first_code (first second : Program) (control : Control first) (symbol : Symbol) :
    (compose first second).code (firstControl first second control) symbol =
      match first.code control symbol with
      | none => some (secondControl first second 0, .write symbol)
      | some (next, action) => some (firstControl first second next, action) := by
  simp only [compose, firstControl, dif_pos control.isLt]
theorem compose_second_code (first second : Program) (control : Control second) (symbol : Symbol) :
    (compose first second).code (secondControl first second control) symbol =
      (second.code control symbol).map (fun (next, action) => (secondControl first second next, action)) := by
  have outside : ¬first.states + 1 + control.val < first.states + 1 := by omega
  simp only [compose, secondControl, dif_neg outside, Nat.add_sub_cancel_left]
theorem compose_second_accept (first second : Program) (control : Control second) :
    (compose first second).accept (secondControl first second control) = second.accept control := by
  have outside : ¬first.states + 1 + control.val < first.states + 1 := by omega
  simp only [compose, secondControl, dif_neg outside, Nat.add_sub_cancel_left]
theorem first_step {first second : Program} {config next : Config first}
    (success : step first config = some next) :
    step (compose first second) (firstConfig first second config) = some (firstConfig first second next) := by
  unfold step at success
  obtain ⟨pair, code, equal⟩ := Option.map_eq_some_iff.mp success
  rcases pair with ⟨control, action⟩
  subst next
  simp only [step, firstConfig, compose_first_code, code, Option.map_some]
theorem first_halt {first second : Program} {config : Config first}
    (halted : step first config = none) :
    step (compose first second) (firstConfig first second config) =
      some (secondConfig first second ⟨0, config.tape⟩) := by
  have code : first.code config.control config.tape.head = none := Option.map_eq_none_iff.mp halted
  simp only [step, firstConfig, compose_first_code, code, Option.map_some]
  rfl
theorem second_step (first second : Program) (config : Config second) :
    step (compose first second) (secondConfig first second config) =
      (step second config).map (secondConfig first second) := by
  simp only [step, secondConfig, compose_second_code, Option.map_map]
  rfl
theorem first_run {first second : Program} (steps : Nat) {start finish : Config first}
    (success : run (step first) steps start = some finish) :
    run (step (compose first second)) steps (firstConfig first second start) =
      some (firstConfig first second finish) := by
  induction steps generalizing start with
  | zero => have same := Option.some.inj success; subst finish; rfl
  | succ steps ih =>
      cases next : step first start with
      | none => simp only [run, next, Option.bind_none] at success; contradiction
      | some middle =>
          have rest : run (step first) steps middle = some finish := by
            simpa only [run, next, Option.bind_some] using success
          rw [run, first_step next, Option.bind_some]
          exact ih rest
theorem second_run (first second : Program) (steps : Nat) (start : Config second) :
    run (step (compose first second)) steps (secondConfig first second start) =
      (run (step second) steps start).map (secondConfig first second) :=
  (run_simulation _ _ _ (fun config => (second_step first second config).symm) steps start).symm
theorem compose_halts_with_accept {first second : Program} {input middle : List Bool} {firstSteps secondSteps : Nat}
    {firstOutput : Config first} {secondOutput : Config second}
    (firstHalts : HaltsAt first input firstSteps firstOutput)
    (clean : firstOutput.tape.denotes = Turing.Tape.mk₁ (middle.map bitSymbol))
    (secondHalts : HaltsAt second middle secondSteps secondOutput) :
    ∃ output : Config (compose first second),
      HaltsAt (compose first second) input (firstSteps + 1 + secondSteps) output ∧
      output.tape.denotes = secondOutput.tape.denotes ∧
      (compose first second).accept output.control = second.accept secondOutput.control := by
  let start : Config second := ⟨0, firstOutput.tape⟩
  have same : (initial second middle).denotes = start.denotes := by
    simp only [initial, Config.denotes, Tape.denotes_ofWord, start, clean]
  obtain ⟨finish, ran, tape⟩ := run_transport second secondSteps (initial second middle) start
    secondOutput same secondHalts.1
  have halted : step second finish = none := halt_transport tape.symm secondHalts.2
  refine ⟨secondConfig first second finish, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show firstSteps + 1 + secondSteps = firstSteps + (secondSteps + 1) by omega, run_add]
    change (run (step (compose first second)) firstSteps (firstConfig first second (initial first input))).bind _ = _
    rw [first_run firstSteps firstHalts.1, Option.bind_some, run, first_halt firstHalts.2,
      Option.bind_some, second_run, ran]
    rfl
  · rw [second_step, halted]
    rfl
  · exact congrArg Turing.TM0.Cfg.Tape tape
  · change (compose first second).accept (secondControl first second finish.control) = _
    rw [compose_second_accept]
    exact congrArg second.accept (congrArg Turing.TM0.Cfg.q tape)
theorem compose_halts {first second : Program} {input middle : List Bool} {firstSteps secondSteps : Nat}
    {firstOutput : Config first} {secondOutput : Config second}
    (firstHalts : HaltsAt first input firstSteps firstOutput)
    (clean : firstOutput.tape.denotes = Turing.Tape.mk₁ (middle.map bitSymbol))
    (secondHalts : HaltsAt second middle secondSteps secondOutput) :
    ∃ output : Config (compose first second),
      HaltsAt (compose first second) input (firstSteps + 1 + secondSteps) output ∧
      output.tape.denotes = secondOutput.tape.denotes := by
  obtain ⟨output, halted, tape, _⟩ := compose_halts_with_accept firstHalts clean secondHalts
  exact ⟨output, halted, tape⟩
end Counting.Machine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
def bootMachine (program : StackMachine.Program) : Machine.Program :=
  Machine.compose (StackBootstrap.program (Registers program)) (machine program)
theorem boot_halts {program : StackMachine.Program} {input : List Bool} {steps : Nat}
    {last : StackMachine.Config program} (halted : StackMachine.HaltsAt program input steps last) :
    ∃ time output,
      time ≤ 2*input.length+3*(Registers program)+6 +
        10*steps*(input.length+program.extraRegisters+steps+4) ∧
      Machine.HaltsAt (bootMachine program) input time output ∧
      output.tape.denotes = (Tape.ofWord last.encoded).denotes := by
  let boot := StackBootstrap.program (Registers program)
  let initialOutput := StackBootstrap.output (Registers program) input
  let source : Machine.Config (machine program) := ⟨0,initialOutput.tape⟩
  have same : source.denotes = (physical (StackMachine.initial program input)).denotes := by
    rw [physical_initial]
    change (⟨0, initialOutput.tape.denotes⟩ : Turing.TM0.Cfg Symbol (Machine.Control (machine program))) =
      ⟨0, (Tape.ofWord (.mark :: (input.map bitSymbol ++ List.replicate (Registers program) .separator))).denotes⟩
    rw [Tape.denotes_ofWord, StackBootstrap.bootstrap_tape]
  obtain ⟨elapsed,finish,bounded,executed,finalTape⟩ := physical_run (StackMachine.initial program input) last
    source same steps halted.1
  have finishHalted : Machine.step (machine program) finish = none :=
    halt_transport finalTape.symm (physical_halted last halted.2)
  refine ⟨(2*input.length+3*(Registers program)+5)+1+elapsed,
    secondConfig boot (machine program) finish,?_,⟨?_,?_⟩,?_⟩
  · simp only [encoded_length, initial_dataLength] at bounded
    have normalized : elapsed ≤ 10*steps*(input.length+program.extraRegisters+steps+4) := by
      convert bounded using 1; ring
    omega
  · change run (Machine.step (Machine.compose boot (machine program))) _
      (firstConfig boot (machine program) (Machine.initial boot input)) = _
    rw [show 2*input.length+3*(Registers program)+5+1+elapsed =
      (2*input.length+3*(Registers program)+5)+(elapsed+1) by omega, run_add,
      first_run _ (StackBootstrap.bootstrap_run (Registers program) input), Option.bind_some,
      run, first_halt (StackBootstrap.bootstrap_halted (Registers program) input), Option.bind_some,
      second_run, executed]
    rfl
  · change Machine.step (Machine.compose boot (machine program)) (secondConfig boot (machine program) finish) = none
    rw [second_step, finishHalted]
    rfl
  · exact congrArg Turing.TM0.Cfg.Tape finalTape
end Counting.StackMachine.Compiler
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
theorem before_output {program : StackMachine.Program} (config : StackMachine.Config program) :
    before config.store 1 = block (config.store 0) := by
  have position : (1 : Register program).val = 1 := by
    rw [Fin.val_one]
  simp only [before, position, stores, List.finRange_succ, List.map_cons, List.take_succ_cons,
    List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
theorem encoded_output {program : StackMachine.Program} (config : StackMachine.Config program) :
    config.encoded = .mark :: ((config.store 0).map bitSymbol ++ .separator ::
      ((config.store 1).map bitSymbol ++ .separator :: after config.store 1)) := by
  rw [encoded_split config 1, before_output]
  simp [block, List.append_assoc]
theorem output_split_length {program : StackMachine.Program} (config : StackMachine.Config program) :
    (config.store 0).length+(config.store 1).length+(after config.store 1).length+3 = config.encoded.length := by
  rw [encoded_output]
  simp only [List.length_cons, List.length_append, List.length_map]
  omega
end Counting.StackMachine.Compiler
end


