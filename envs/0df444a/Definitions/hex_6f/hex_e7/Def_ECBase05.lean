-- Prove2me | Definitions.hex_6f.hex_e7.Def_ECBase05
-- name    : ECBase05
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:23:35.28759+00:00
-- url     : https://prove2.me/theorems/6fe793de-bd81-5d95-87e2-0332fbd2d70b
-- title:
--   Entropy under commuting averages of unitary conjugations
-- statement:
--   Let $S$ be von Neumann entropy in nats. Let $A$ and $B$ be uniform averages over two nonempty finite families of unitary conjugations. If each conjugation in one family commutes with each conjugation in the other, then every state $\rho$ satisfies
--   $$
--   S(\rho)+S(A(B(\rho)))\le S(A(\rho))+S(B(\rho)).
--   $$
--   The proof uses concavity of quantum conditional entropy and converts the entropy identities in bits to nats.
-- source:
--   Jinzhao Wang, Classical capacity of quantum channels is extensively superadditive, Lean sources at https://github.com/JWang226/Non-additivity-of-Classical-Capacities/tree/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap. Adapted for Lean 4.33.1 from EntropyTwirl.

import Definitions.hex_50.hex_3b.Def_ECBase04
import Definitions.hex_29.hex_41.Def_ECQit11

section

/- CapacityGap.EntropyTwirl -/
/-! Strong subadditivity applied to two independent commuting random-unitary erasures. -/
noncomputable section
namespace Nonadditivity.EntropyTwirl
open Entropy Channels QIT
open FlagEntropy (toState toState_entropy)
open scoped Matrix ComplexOrder NNReal
variable {d I J : Type*} [Fintype d] [DecidableEq d]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def family {K : Type*} [Fintype K] (p : K → ℝ≥0) (h : ∑ i, p i = 1)
    (s : K → QIT.State d) : QIT.Ensemble K d := ⟨p,h,s⟩

/-- With a common prior, mixing signal ensembles can only reduce their
average Holevo information. This is a consequence of quantum SSA. -/
theorem mixture_holevo (p : I → ℝ≥0) (hp : ∑ i, p i = 1)
    (q : J → ℝ≥0) (hq : ∑ j, q j = 1) (s : J → I → QIT.State d) :
    (family p hp (fun i => (family q hq (fun j => s j i)).averageState)).holevoInformation ≤
    ∑ j, (q j : ℝ) * (family p hp (s j)).holevoInformation := by
  classical
  let E (j : J) := family p hp (s j)
  let M := family p hp (fun i => (family q hq (fun j => s j i)).averageState)
  let C := family q hq (fun j => (E j).cqState)
  have havg : C.averageState = M.cqState := by
    apply QIT.State.ext
    ext ⟨i,a⟩ ⟨k,b⟩ : 1
    simp only [C, M, E, QIT.Ensemble.averageState_matrix, QIT.Ensemble.cqState_matrix,
      family, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      NNReal.smul_def, Complex.real_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  let H : ℝ := -(∑ i, QIT.xlog2 (p i))
  have cond (a : I → QIT.State d) : (family p hp a).cqState.conditionalEntropy =
      H - (family p hp a).holevoInformation := by
    rw [QIT.State.conditionalEntropy_eq, QIT.Ensemble.cqState_marginalB_eq_averageState,
      QIT.cqState_vonNeumann, QIT.Ensemble.holevoInformation_def]
    dsimp [H, family]
    ring
  have conc := QIT.State.conditionalEntropy_concave C
  rw [havg] at conc
  change (∑ j, (q j : ℝ) * (E j).cqState.conditionalEntropy) ≤ M.cqState.conditionalEntropy at conc
  simp only [E, M, cond, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at conc
  have hq' : (∑ j, (q j : ℝ)) = 1 := by exact_mod_cast hq
  rw [hq', one_mul] at conc
  linarith only [conc]

private def uniformWeight (K : Type*) [Fintype K] : K → ℝ≥0 := fun _ => (Fintype.card K : ℝ≥0)⁻¹
private theorem sum_weights (K : Type*) [Fintype K] [Nonempty K] :
    ∑ j, uniformWeight K j = 1 := by simp [uniformWeight, Fintype.card_ne_zero]

variable [Nonempty I] [Nonempty J]

/-- Actual output state of the uniform random-unitary channel. -/
def twirl {K : Type*} [Fintype K] [Nonempty K] (U : K → unitary (Matrix d d ℂ))
    (ρ : DensityMatrix d) := (KrausChannel.uniformUnitary U).output ρ

private theorem average_orbit {K : Type*} [Fintype K] [Nonempty K]
    (U : K → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    (family _ (sum_weights K) (fun k => toState (ρ.unitaryConjugate (U k)))).averageState =
      toState (twirl U ρ) := by
  apply QIT.State.ext
  rw [QIT.Ensemble.averageState_matrix]
  change _ = (KrausChannel.uniformUnitary U).map ρ.matrix
  rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
  apply Finset.sum_congr rfl
  intro k _
  ext a b : 1
  simp [family, toState, uniformWeight, DensityMatrix.unitaryConjugate,
    NNReal.smul_def, Complex.real_smul, smul_eq_mul, Matrix.star_eq_conjTranspose]

private theorem average_const {K : Type*} [Fintype K] [Nonempty K] (x : ℝ) :
    (∑ j, (uniformWeight K j : ℝ) * x) = x := by
  rw [← Finset.sum_mul]
  have h : ∑ j, (uniformWeight K j : ℝ) = 1 := by exact_mod_cast sum_weights K
  rw [h, one_mul]

private theorem conjugate_twirl {K : Type*} [Fintype K] [Nonempty K]
    (U : K → unitary (Matrix d d ℂ)) (V : unitary (Matrix d d ℂ))
    (h : ∀ (k : K) (ρ : DensityMatrix d),
      (ρ.unitaryConjugate (U k)).unitaryConjugate V = (ρ.unitaryConjugate V).unitaryConjugate (U k))
    (ρ : DensityMatrix d) : twirl U (ρ.unitaryConjugate V) = (twirl U ρ).unitaryConjugate V := by
  apply Entropy.DensityMatrix.ext
  change (KrausChannel.uniformUnitary U).map _ = _ * ((KrausChannel.uniformUnitary U).map _) * _
  simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun A : Matrix d d ℂ => ((1/(Fintype.card K:ℝ):ℝ):ℂ) • A)
    (congrArg DensityMatrix.matrix (h k ρ).symm)

private theorem unitary_entropy (a : DensityMatrix d) (D : unitary (Matrix d d ℂ)) :
      (toState (a.unitaryConjugate D)).vonNeumann = (toState a).vonNeumann :=
    mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
      (by rw [toState_entropy, toState_entropy, DensityMatrix.unitaryConjugate_entropy])

private theorem orbit {K : Type*} [Fintype K] [Nonempty K] (A : K → unitary (Matrix d d ℂ))
      (a : DensityMatrix d) :
      (family _ (sum_weights K) (fun k => toState (a.unitaryConjugate (A k)))).holevoInformation =
        (toState (twirl A a)).vonNeumann - (toState a).vonNeumann := by
    rw [QIT.Ensemble.holevoInformation_def, average_orbit]
    change _ - (∑ k, (uniformWeight K k : ℝ) * (toState (a.unitaryConjugate (A k))).vonNeumann) = _
    simp only [unitary_entropy, average_const]

/-- The two-site entropy inequality for commuting unitary conjugations, in
nats, for every density matrix on the entire finite space. -/
theorem commutingTwirlEntropy (U : I → unitary (Matrix d d ℂ)) (V : J → unitary (Matrix d d ℂ))
    (hc : ∀ i j (ρ : DensityMatrix d), (ρ.unitaryConjugate (U i)).unitaryConjugate (V j) =
       (ρ.unitaryConjugate (V j)).unitaryConjugate (U i))
    (ρ : DensityMatrix d) :
    ρ.vonNeumann + (twirl U (twirl V ρ)).vonNeumann ≤
      (twirl U ρ).vonNeumann + (twirl V ρ).vonNeumann := by
  have h := mixture_holevo (uniformWeight I) (sum_weights I) (uniformWeight J) (sum_weights J)
    (fun j i => toState ((ρ.unitaryConjugate (V j)).unitaryConjugate (U i)))
  have swap (i : I) : (fun j => toState ((ρ.unitaryConjugate (V j)).unitaryConjugate (U i))) =
      fun j => toState ((ρ.unitaryConjugate (U i)).unitaryConjugate (V j)) := funext fun j =>
        congrArg toState (hc i j ρ).symm
  have hx (i : I) : twirl V (ρ.unitaryConjugate (U i)) = (twirl V ρ).unitaryConjugate (U i) :=
    conjugate_twirl V _ (fun j a => (hc i j a).symm) _
  have sig (i : I) :
      (family _ (sum_weights J) (fun j => toState ((ρ.unitaryConjugate (V j)).unitaryConjugate (U i)))).averageState =
      toState ((twirl V ρ).unitaryConjugate (U i)) := by
    rw [swap, average_orbit, hx]
  have he := congrArg (fun v : I → QIT.State d => (family _ (sum_weights I) v).holevoInformation) (funext sig)
  have result := le_trans (he.trans (orbit U (twirl V ρ))).symm.le h
  have rhs (j : J) := orbit U (ρ.unitaryConjugate (V j))
  have comm (j : J) : twirl U (ρ.unitaryConjugate (V j)) = (twirl U ρ).unitaryConjugate (V j) :=
    conjugate_twirl U _ (fun i a => hc i j a) _
  have bound : (toState (twirl U (twirl V ρ))).vonNeumann - (toState (twirl V ρ)).vonNeumann ≤
      (toState (twirl U ρ)).vonNeumann - (toState ρ).vonNeumann := by
    refine result.trans_eq ?_
    rw [← average_const (K := J) ((toState (twirl U ρ)).vonNeumann - (toState ρ).vonNeumann)]
    apply Finset.sum_congr rfl
    intro j _
    have v := rhs j
    rw [comm, unitary_entropy, unitary_entropy] at v
    exact congrArg ((uniformWeight J j : ℝ) * ·) v
  have hn := mul_le_mul_of_nonneg_right bound (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  simp only [sub_mul, toState_entropy] at hn
  linarith only [hn]

end Nonadditivity.EntropyTwirl
end
end


