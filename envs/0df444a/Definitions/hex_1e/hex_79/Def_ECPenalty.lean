-- Prove2me | Definitions.hex_1e.hex_79.Def_ECPenalty
-- name    : ECPenalty
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:46:32.829379+00:00
-- url     : https://prove2.me/theorems/1e79f53f-4d3c-5e4c-81e4-ef1d67c7ff34
-- title:
--   Charging exceptional factors by input dimension
-- statement:
--   An exceptional channel can be simulated after retaining its input. Data processing and two conditional entropy bounds show that removing the exceptional factors costs at most twice their log input dimension per use, even on entangled codewords.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include QIT.Information.Entropy.ConditionalEntropyConcavity, CapacityGap.Operational, CapacityGap.DeterministicExceptional, CapacityGap.DeterministicChannelsPartition, CapacityGap.CatalogueSharpInputPenalty. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93). Adapted from QuAIR, Lean-QIT, revision c1d59b133b56e3d79efb11ee46a728d290f761f5 (Apache-2.0).

import Definitions.hex_44.hex_16.Def_ECWeyl
import Definitions.hex_fe.hex_23.Def_ECQBounds
import Mathlib.Data.Matrix.Basis

/- QIT.Information.Entropy.ConditionalEntropyConcavity -/
section
namespace QIT
variable {ι a b : Type*} [Fintype ι] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem Ensemble.marginalBipartiteB_probs (E : Ensemble ι (Prod a b)) :
    E.marginalBipartiteB.probs = E.probs := rfl

theorem Ensemble.marginalBipartiteB_states (E : Ensemble ι (Prod a b)) (x : ι) :
    E.marginalBipartiteB.states x = (E.states x).marginalB := rfl

omit [DecidableEq a] [DecidableEq b] in
theorem partialTraceA_add (X Y : CMatrix (a × b)) :
    partialTraceA (X + Y) = partialTraceA X + partialTraceA Y := by
  ext i j
  simp [partialTraceA, Finset.sum_add_distrib]

end QIT
end

/- CapacityGap.Operational -/
section
noncomputable section

namespace Nonadditivity.Operational

open ActualConsequences RegularizedHolevo Channels Channels.KrausChannel
open Filter Topology
open scoped Matrix Kronecker

private def regroupPairs (α β : Type*) : (n : ℕ) →
    PositiveTensorIndex (α × β) n ≃ PositiveTensorIndex α n × PositiveTensorIndex β n
  | 0 => Equiv.refl _
  | n + 1 => ((regroupPairs α β n).prodCongr (Equiv.refl _)).trans
      (Equiv.prodProdProdComm _ _ _ _)

section
variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

private theorem regroupPairs_kraus (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (n : ℕ) (k : PositiveTensorIndex (κ × η) n) (a : PositiveTensorIndex (ο × ν) n)
    (b : PositiveTensorIndex (ι × μ) n) :
    (positiveTensorPower (T.tensor S) n).kraus k a b =
      ((positiveTensorPower T n).tensor (positiveTensorPower S n)).kraus
        (regroupPairs κ η n k) (regroupPairs ο ν n a) (regroupPairs ι μ n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (positiveTensorPower (T.tensor S) n).kraus k.1 a.1 b.1 *
      (T.kraus k.2.1 a.2.1 b.2.1 * S.kraus k.2.2 a.2.2 b.2.2) = _
    rw [ih]
    exact mul_mul_mul_comm _ _ _ _

/-- The Holevo information of `n+1` parallel joint uses equals that of the tensor
of the two blocks. The input-basis shuffle preserves every entangled signal. -/
theorem paired_power_holevoBits [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) (n : ℕ) :
    (positiveTensorPower (T.tensor S) n).holevoBits =
      ((positiveTensorPower T n).tensor (positiveTensorPower S n)).holevoBits := by
  let A := positiveTensorPower (T.tensor S) n
  let ei := regroupPairs ι μ n
  let eo := regroupPairs ο ν n
  rw [← holevoBits_reindex A ei eo]
  apply holevoBits_eq_of_map_eq
  intro X
  symm
  apply map_eq_of_kraus_equiv _ _ (regroupPairs κ η n)
  intro k
  ext a b
  simpa only [Equiv.apply_symm_apply] using!
    (regroupPairs_kraus T S n ((regroupPairs κ η n).symm k)
      ((regroupPairs ο ν n).symm a) ((regroupPairs ι μ n).symm b)).symm
end
end Nonadditivity.Operational
end
end

/- CapacityGap.DeterministicExceptional -/
section
/-! Exceptional quantum outputs in the deterministic catalogue argument.
Entropy and mutual information in this file are measured in bits. -/

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open scoped BigOperators

/-- Discarding the exceptional output costs at most twice its log dimension,
even when each codeword is entangled across the good and exceptional systems. -/
theorem holevo_le_marginal_add_two_log_card {ι E G : Type*}
    [Fintype ι] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
    (ensemble : QIT.Ensemble ι (E × G)) :
    ensemble.holevoInformation ≤ ensemble.marginalBipartiteB.holevoInformation +
      2 * QIT.log2 (Fintype.card E) := by
  classical
  let L := QIT.log2 (Fintype.card E)
  have h₁ := ensemble.averageState.conditionalEntropy_le_log_card_left
  rw [QIT.State.conditionalEntropy_eq] at h₁
  have h₂ (i : ι) : -L ≤ (ensemble.states i).vonNeumann -
      (ensemble.states i).marginalB.vonNeumann :=
    (ensemble.states i).conditionalEntropy_neg_log_card_left_le
  have weights : (∑ i, (ensemble.probs i).toReal) = 1 := by
    exact_mod_cast ensemble.weights_sum
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left (h₂ i) (ensemble.probs i).coe_nonneg)
  simp only [← Finset.sum_mul, weights, one_mul, mul_sub, Finset.sum_sub_distrib] at hsum
  simp only [QIT.Ensemble.holevoInformation, QIT.Ensemble.marginalBipartiteB_averageState,
    QIT.Ensemble.marginalBipartiteB_probs, QIT.Ensemble.marginalBipartiteB_states]
  dsimp [L] at hsum
  linarith

open Channels Entropy StateEnsembles
open scoped Kronecker

variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]

private theorem partialTraceA_zero (a b : Type*) [Fintype a] :
    QIT.partialTraceA (a := a) (b := b) 0 = 0 := by
  ext i j
  simp [QIT.partialTraceA]

omit [DecidableEq E] [DecidableEq G] in
/-- On arbitrary inputs, tracing out the first output of a product channel
is exactly the good channel applied to the second input marginal. -/
theorem partialTraceA_tensor_map (T : KrausChannel A E K) (S : KrausChannel B G H)
    (X : Matrix (A × B) (A × B) ℂ) :
    QIT.partialTraceA ((T.tensor S).map X) = S.map (QIT.partialTraceA X) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [KrausChannel.map_zero, partialTraceA_zero E G, partialTraceA_zero A B, KrausChannel.map_zero]
  | h_add X Y hX hY => simp only [KrausChannel.map_add, QIT.partialTraceA_add, hX, hY]
  | h_std_basis i j x =>
    obtain ⟨a, b⟩ := i
    obtain ⟨a', b'⟩ := j
    rw [← mul_one x, ← Matrix.single_kronecker_single, KrausChannel.tensor_map]
    let U := Matrix.single a a' x
    let V := Matrix.single b b' (1 : ℂ)
    change QIT.partialTraceA (Matrix.kronecker (T.map U) (S.map V)) =
      S.map (QIT.partialTraceA (Matrix.kronecker U V))
    rw [QIT.partialTraceA_kronecker (T.map U) (S.map V),
      QIT.partialTraceA_kronecker U V, KrausChannel.trace_map]
    exact (S.map_smul _ _).symm

private def vendorMarginal (ρ : DensityMatrix (E × G)) : DensityMatrix G :=
  let σ := (FlagEntropy.toState ρ).marginalB
  ⟨σ.matrix, σ.pos, σ.trace_eq_one⟩

private def vendorToQIT {outputs : Set (DensityMatrix G)}
    (e : Ensemble outputs) : QIT.Ensemble (Fin e.size) G where
  probs i := ⟨e.weight i, e.weight_nonneg i⟩
  weights_sum := by
    apply NNReal.eq
    erw [NNReal.coe_sum, NNReal.coe_one]
    exact e.weight_sum
  states i := FlagEntropy.toState (e.state i)

private theorem vendor_average {outputs : Set (DensityMatrix G)} (e : Ensemble outputs) :
    (vendorToQIT e).averageState = FlagEntropy.toState e.average := by
  apply QIT.State.ext
  change (∑ i, (⟨e.weight i, e.weight_nonneg i⟩ : NNReal) • (e.state i).matrix) =
    ∑ i, (e.weight i : ℂ) • (e.state i).matrix
  rfl

private theorem vendor_information {outputs : Set (DensityMatrix G)} (e : Ensemble outputs) :
    (vendorToQIT e).holevoInformation * Real.log 2 = e.information := by
  simp only [QIT.Ensemble.holevoInformation, vendor_average, sub_mul, Finset.sum_mul,
    FlagEntropy.toState_entropy, Ensemble.information]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change e.weight i * (FlagEntropy.toState (e.state i)).vonNeumann * Real.log 2 = _
  rw [mul_assoc, FlagEntropy.toState_entropy]

private def goodEnsemble (T : KrausChannel A E K) (S : KrausChannel B G H)
    (e : Ensemble (T.tensor S).outputs) : Ensemble S.outputs where
  size := e.size
  weight := e.weight
  weight_nonneg := e.weight_nonneg
  weight_sum := e.weight_sum
  state i := vendorMarginal (e.state i)
  state_mem i := by
    obtain ⟨ρ, hρ⟩ := e.state_mem i
    refine ⟨vendorMarginal ρ, ?_⟩
    rw [← hρ]
    apply DensityMatrix.ext
    exact (partialTraceA_tensor_map T S ρ.matrix).symm

/-- The normalized Holevo supremum over all output ensembles of two actual
Kraus channels obeys the exceptional-output penalty in bits. -/
theorem tensor_holevoBits_le_good_add_two_log_card [Nonempty A] [Nonempty B] [Nonempty G]
    (T : KrausChannel A E K) (S : KrausChannel B G H) :
    (T.tensor S).holevoBits ≤ S.holevoBits + 2 * QIT.log2 (Fintype.card E) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [KrausChannel.holevoBits_def, KrausChannel.holevoBits_def, div_le_iff₀ hlog,
    add_mul, div_mul_cancel₀ _ hlog.ne']
  obtain ⟨ρ, hρ⟩ := (T.tensor S).outputs_nonempty
  change sSup (Set.range (fun e : Ensemble (T.tensor S).outputs => e.information)) ≤ _
  apply csSup_le
  · exact ⟨(StateEnsembles.singleton ρ hρ).information, StateEnsembles.singleton ρ hρ, rfl⟩
  rintro _ ⟨e, rfl⟩
  let g := goodEnsemble T S e
  have h := holevo_le_marginal_add_two_log_card (vendorToQIT e)
  have hg : (vendorToQIT e).marginalBipartiteB = vendorToQIT g := rfl
  rw [hg] at h
  have h' := mul_le_mul_of_nonneg_right h hlog.le
  rw [vendor_information e, add_mul] at h'
  have hg' : g.information ≤ S.holevo :=
    le_csSup (information_bddAbove S.outputs) ⟨g, rfl⟩
  exact h'.trans (add_le_add ((vendor_information g).le.trans hg') le_rfl)

open RegularizedHolevo

/-- In a positive tensor power, the exceptional penalty per use is independent
of the blocklength and of entanglement across repetitions. -/
theorem normalized_tensor_le_good_add_two_log_card
    [Nonempty A] [Nonempty B] [Nonempty E] [Nonempty G]
    (T : KrausChannel A E K) (S : KrausChannel B G H) (n : ℕ) :
    normalizedPowerHolevo (T.tensor S) n ≤ normalizedPowerHolevo S n +
      2 * QIT.log2 (Fintype.card E) := by
  have h := tensor_holevoBits_le_good_add_two_log_card (positiveTensorPower T n)
    (positiveTensorPower S n)
  rw [positiveTensorIndex_card] at h
  simp only [QIT.log2, Nat.cast_pow, Real.log_pow] at h ⊢
  unfold normalizedPowerHolevo
  rw [Operational.paired_power_holevoBits, div_le_iff₀ (by positivity)]
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  convert! h using 1
  ring

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.DeterministicChannelsPartition -/
section
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo

namespace Relabel

private def refl (T : FiniteQuantumChannel) : Relabel T T :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩

private def trans {A B C : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel B C) :
    Relabel A C :=
  ⟨e.i.trans f.i, e.o.trans f.o, e.k.trans f.k,
    fun u a b => (e.entries u a b).trans (f.entries _ _ _)⟩

private def prod {A B C D : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel C D) :
    Relabel (tensorChannel A C) (tensorChannel B D) where
  i := e.i.prodCongr f.i
  o := e.o.prodCongr f.o
  k := e.k.prodCongr f.k
  entries u a b := congrArg₂ (· * ·) (e.entries u.1 a.1 b.1) (f.entries u.2 a.2 b.2)

private def groupLeft (A B C : FiniteQuantumChannel) :
    Relabel (tensorChannel A (tensorChannel B C)) (tensorChannel (tensorChannel A B) C) :=
  ⟨(Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm,
    fun _ _ _ => (mul_assoc _ _ _).symm⟩

private def swapFirstTwo (α β γ : Type) : α × β × γ ≃ β × α × γ where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapLeft (A B C : FiniteQuantumChannel) :
    Relabel (tensorChannel A (tensorChannel B C)) (tensorChannel B (tensorChannel A C)) :=
  ⟨swapFirstTwo _ _ _, swapFirstTwo _ _ _, swapFirstTwo _ _ _,
    fun _ _ _ => mul_left_comm _ _ _⟩

private def unitSplit :
    Relabel (channelProduct []) (tensorChannel (channelProduct []) (channelProduct [])) where
  i := (Equiv.uniqueProd Unit Unit).symm
  o := (Equiv.uniqueProd Unit Unit).symm
  k := (Equiv.uniqueProd Unit Unit).symm
  entries u a b := by
    cases u; cases a; cases b
    change (1 : ℂ) = 1 * 1
    simp

end Relabel

private def partitionProduct {α : Type} (f : α → FiniteQuantumChannel) (bad : α → Bool) :
    (xs : List α) → Relabel (channelProduct (xs.map f))
      (tensorChannel (channelProduct ((xs.filter bad).map f))
        (channelProduct ((xs.filter (fun x => !bad x)).map f)))
  | [] => Relabel.unitSplit
  | x :: xs => by
    let B := channelProduct ((xs.filter bad).map f)
    let G := channelProduct ((xs.filter (fun y => !bad y)).map f)
    let e := (Relabel.refl (f x)).prod (partitionProduct f bad xs)
    cases h : bad x with
    | false => simpa only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true,
        decide_true, ↓reduceIte, List.map_cons] using! e.trans (Relabel.swapLeft (f x) B G)
    | true => simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true,
        decide_true, ↓reduceIte, List.map_cons] using! e.trans (Relabel.groupLeft (f x) B G)

/-- The discarded factors may be interleaved arbitrarily with good ones,
and the input may be entangled over all factors and all repeated uses. -/
theorem ordered_rate_le_good {α : Type} (xs : List α) (f : α → FiniteQuantumChannel)
    (bad : α → Bool) (n : ℕ) :
    normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct ((xs.filter (fun x => !bad x)).map f)).channel n +
      2 * QIT.log2 (Fintype.card (channelProduct ((xs.filter bad).map f)).Output) := by
  rw [(partitionProduct f bad xs).normalized_eq n]
  exact normalized_tensor_le_good_add_two_log_card _ _ n

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.CatalogueSharpInputPenalty -/
section
/-! The exceptional factors can be retained as noiseless inputs during the
entropy estimate and processed afterwards. This charges only their input
dimensions, including when the encoded states entangle all the factors. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open ActualConsequences Channels Entropy StateEnsembles Operational RegularizedHolevo
open scoped BigOperators NNReal Kronecker

private def qChannel (T : FiniteQuantumChannel) : QIT.Channel T.Input T.Output where
  map := QIT.MatrixMap.ofKraus T.channel.kraus
  completelyPositive := QIT.MatrixMap.ofKraus_completelyPositive _
  tracePreserving := T.channel.trace_map
  mapsPositive := T.channel.map_posSemidef

/-- Simulation by input and output processing, with arbitrary reference systems
allowed in parallel copies. -/
private structure Processing (T S : FiniteQuantumChannel) where
  before : QIT.Channel T.Input S.Input
  after : QIT.Channel S.Output T.Output
  applies : ∀ X, T.channel.map X = after.map (S.channel.map (before.map X))

private def Processing.tensor {T S U V : FiniteQuantumChannel}
    (a : Processing T S) (b : Processing U V) :
    Processing (tensorChannel T U) (tensorChannel S V) where
  before := a.before.prod b.before
  after := a.after.prod b.after
  applies := by
    change ∀ X : Matrix (T.Input × U.Input) (T.Input × U.Input) ℂ,
      (T.channel.tensor U.channel).map X = (a.after.prod b.after).map
        ((S.channel.tensor V.channel).map ((a.before.prod b.before).map X))
    intro X
    induction X using Matrix.induction_on' with
    | h_zero =>
      simp only [KrausChannel.map_zero, map_zero]
    | h_add X Y hX hY =>
      simp only [KrausChannel.map_add, map_add, hX, hY]
    | h_std_basis i j x =>
      obtain ⟨i, k⟩ := i
      obtain ⟨j, l⟩ := j
      have single : Matrix.single (i,k) (j,l) x = Matrix.kronecker
          (Matrix.single i j x) (Matrix.single k l (1 : ℂ)) := by
        simp only [Matrix.kronecker, Matrix.single_kronecker_single, mul_one]
      rw [single, QIT.Channel.prod_map_kronecker]
      erw [KrausChannel.tensor_map T.channel U.channel, KrausChannel.tensor_map S.channel V.channel]
      let M := Matrix.single i j x
      let N := Matrix.single k l (1 : ℂ)
      change Matrix.kronecker (T.channel.map M) (U.channel.map N) =
        (a.after.prod b.after).map (Matrix.kronecker
          (S.channel.map (a.before.map M)) (V.channel.map (b.before.map N)))
      rw [QIT.Channel.prod_map_kronecker, a.applies M, b.applies N]

private def Processing.power {T S : FiniteQuantumChannel} (h : Processing T S) :
    (n : ℕ) → Processing (blockChannel T n) (blockChannel S n)
  | 0 => h
  | n + 1 => (h.power n).tensor h

private def qEnsemble {o : Type*} [Fintype o] [DecidableEq o]
    {states : Set (DensityMatrix o)} (e : Ensemble states) :
    QIT.Ensemble (Fin e.size) o where
  probs i := ⟨e.weight i, e.weight_nonneg i⟩
  weights_sum := by
    apply NNReal.coe_injective
    exact (NNReal.coe_sum Finset.univ (fun i ↦ (⟨e.weight i, e.weight_nonneg i⟩ : ℝ≥0))).trans e.weight_sum
  states i := FlagEntropy.toState (e.state i)

private theorem qEnsemble_information {o : Type*} [Fintype o] [DecidableEq o]
    {states : Set (DensityMatrix o)} (e : Ensemble states) :
    (qEnsemble e).holevoInformation * Real.log 2 = e.information := by
  have avg : (qEnsemble e).averageState = FlagEntropy.toState e.average := by
    apply QIT.State.ext
    rfl
  rw [QIT.Ensemble.holevoInformation_def, sub_mul, avg, FlagEntropy.toState_entropy,
    Finset.sum_mul, Ensemble.information]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change e.weight i * (FlagEntropy.toState (e.state i)).vonNeumann * Real.log 2 = _
  rw [mul_assoc, FlagEntropy.toState_entropy]

private theorem cq_chi {ι o : Type*} [Fintype ι] [DecidableEq ι] [Fintype o]
    [DecidableEq o] (e : QIT.Ensemble ι o) :
    QIT.mutualInformation e.cqState = e.holevoInformation := by
  unfold QIT.mutualInformation QIT.Ensemble.holevoInformation
  rw [QIT.cqState_marginalA_vonNeumann, QIT.Ensemble.cqState_marginalB_eq_averageState,
    QIT.cqState_vonNeumann]
  ring

private theorem Processing.chi_le {T S : FiniteQuantumChannel} (h : Processing T S) :
    T.chi ≤ S.chi := by
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  apply csSup_le
  · obtain ⟨ρ, hρ⟩ := T.channel.outputs_nonempty
    exact ⟨_, singleton ρ hρ, rfl⟩
  rintro _ ⟨e, rfl⟩
  choose input hi using e.state_mem
  let lift (i : Fin e.size) : DensityMatrix S.Input :=
    let σ := h.before.applyState (FlagEntropy.toState (input i))
    ⟨σ.matrix, σ.pos, σ.trace_eq_one⟩
  let g : Ensemble S.channel.outputs :=
    ⟨e.size, e.weight, e.weight_nonneg, e.weight_sum, fun i => S.channel.output (lift i),
      fun i => ⟨lift i, rfl⟩⟩
  have cq : (((QIT.Channel.idChannel (Fin e.size)).prod h.after).applyState
      (qEnsemble g).cqState) = (qEnsemble e).cqState := by
    apply QIT.State.ext
    rw [QIT.applyState_id_prod_cqState_matrix, QIT.Ensemble.cqState_matrix]
    apply Finset.sum_congr rfl
    intro i _
    change _ • Matrix.kronecker _ (h.after.map (S.channel.map
      (h.before.map (input i).matrix))) = _ • Matrix.kronecker _ (e.state i).matrix
    rw [← h.applies, ← hi i]
    rfl
  have dpi := QIT.mutualInformation_dataProcessing_local_channels_ge (qEnsemble g).cqState
    (QIT.Channel.idChannel (Fin e.size)) h.after
  rw [cq, cq_chi, cq_chi] at dpi
  have vendor := mul_le_mul_of_nonneg_right dpi (Real.log_pos one_lt_two).le
  rw [qEnsemble_information, qEnsemble_information] at vendor
  exact vendor.trans (le_csSup (information_bddAbove S.channel.outputs) ⟨g, rfl⟩)

private theorem id_map {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) :
    (QIT.Channel.idChannel d).map X = X := by
  simp [QIT.Channel.idChannel, QIT.MatrixMap.ofKraus]

private def Processing.refl (T : FiniteQuantumChannel) : Processing T T :=
  ⟨QIT.Channel.idChannel _, QIT.Channel.idChannel _, fun _ => by rw [id_map, id_map]⟩

private def inputIdentity (T : FiniteQuantumChannel) : FiniteQuantumChannel :=
  .ofKraus (KrausChannel.identity (ι := T.Input))

private def retainInput (T : FiniteQuantumChannel) (bad : Bool) : FiniteQuantumChannel :=
  if bad then inputIdentity T else T

private def simulateRetained (T : FiniteQuantumChannel) :
    (bad : Bool) → Processing T (retainInput T bad)
  | false => Processing.refl T
  | true => by
    change Processing T (inputIdentity T)
    refine ⟨QIT.Channel.idChannel _, qChannel T, fun X => ?_⟩
    change T.channel.map X = T.channel.map ((KrausChannel.identity (ι := T.Input)).map
      ((QIT.Channel.idChannel T.Input).map X))
    rw [id_map X, KrausChannel.identity_map]

private def simulateProduct {α : Type} (f : α → FiniteQuantumChannel) (bad : α → Bool) :
    (xs : List α) → Processing (channelProduct (xs.map f))
      (channelProduct (xs.map (fun x => retainInput (f x) (bad x))))
  | [] => Processing.refl _
  | x :: xs => (simulateRetained (f x) (bad x)).tensor (simulateProduct f bad xs)

private theorem identity_output_card (xs : List FiniteQuantumChannel) :
    Fintype.card (channelProduct (xs.map inputIdentity)).Output =
      Fintype.card (channelProduct xs).Input := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Fintype.card (x.Input × (channelProduct (xs.map inputIdentity)).Output) =
      Fintype.card (x.Input × (channelProduct xs).Input)
    simp only [Fintype.card_prod, ih]

/-- At every positive blocklength, delaying the exceptional channels charges
twice the logarithm of their input dimension per use. -/
theorem ordered_rate_le_good_input {α : Type} (xs : List α) (f : α → FiniteQuantumChannel)
    (bad : α → Bool) (n : ℕ) :
    normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct ((xs.filter (fun x => !bad x)).map f)).channel n +
      2 * QIT.log2 (Fintype.card (channelProduct ((xs.filter bad).map f)).Input) := by
  let f' := fun x => retainInput (f x) (bad x)
  have pre : normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct (xs.map f')).channel n :=
    div_le_div_of_nonneg_right (((simulateProduct f bad xs).power n).chi_le) (by positivity)
  have keep : (xs.filter (fun x => !bad x)).map f' = (xs.filter (fun x => !bad x)).map f := by
    apply List.map_congr_left
    intro x hx
    have inactive := (List.mem_filter.mp hx).2
    cases h : bad x <;> simp_all [f', retainInput]
  have exc : (xs.filter bad).map f' = ((xs.filter bad).map f).map inputIdentity := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [f', retainInput, (List.mem_filter.mp hx).2]
  have bound := ordered_rate_le_good xs f' bad n
  rw [keep, exc, identity_output_card] at bound
  exact pre.trans bound
end Nonadditivity.DeterministicCatalogue
end
end


