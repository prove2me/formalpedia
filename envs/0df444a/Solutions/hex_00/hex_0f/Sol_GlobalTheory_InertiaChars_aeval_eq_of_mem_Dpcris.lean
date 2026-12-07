-- Prove2me | solution 1 for GlobalTheory.InertiaChars.aeval_eq_of_mem_Dpcris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:33:53.855677+00:00
-- url     : https://prove2.me/submissions/58433a2e-4b30-4fcf-9316-caedac742666

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_ad.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPolyPow
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_f7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootsOfUnityCharacterHom
import Definitions.hex_97.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExtendCharacterTrivialOnNormal
import Definitions.hex_05.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPoly
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqOfMemDpcris
import Theorems.hex_bf.hex_8c.Thm_GlobalTheory_InertiaChars_actVB_mul
import Theorems.hex_35.hex_d5.Thm_GlobalTheory_InertiaChars_actVB_one
import Theorems.hex_6c.hex_84.Thm_GlobalTheory_InertiaChars_aeval_actVB
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_4a.hex_13.Thm_GlobalTheory_PassPoly_Dpcris_stable
import Theorems.hex_af.hex_54.Thm_GlobalTheory_PassPoly_mem_Dpcris_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
noncomputable section
open GlobalTheory GlobalTheory.InertiaChars
open TensorProduct
namespace GlobalTheory.InertiaChars
theorem _root_.solution {G : Type} [Group G] {Qp K₀ K K₀' K' : Type} [Field Qp] [Field K₀] [Field K]
    [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower Qp K' BdR]
    [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
    (PC : PotCrysData G Qp K₀ K K₀' K' B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V) (g s : G) (hgs : s⁻¹ * g ∈ PC.H) (q : LL[X]) (x : V ⊗[Qp] B)
    (hx : x ∈ PC.Dpcris ρ) :
    (aeval (actVB PC.PD ρ g) q) x = (aeval (actVB PC.PD ρ s) q) x := by
  have hpow : ∀ n : ℕ, actVB PC.PD ρ (g ^ n) x = actVB PC.PD ρ (s ^ n) x ∧
      actVB PC.PD ρ (s ^ n) x ∈ PC.Dpcris ρ := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero, pow_zero], by rw [pow_zero, actVB_one]; exact hx⟩
    | succ n ih =>
      have hy := ih.2
      have e1 : actVB PC.PD ρ g (actVB PC.PD ρ (s ^ n) x) = actVB PC.PD ρ s (actVB PC.PD ρ (s ^ n) x) := by
        rw [show g = s * (s⁻¹ * g) by group, actVB_mul,
          (GlobalTheory.PassPoly.mem_Dpcris_iff PC ρ _).1 hy _ hgs]
      refine ⟨?_, ?_⟩
      · rw [pow_succ', actVB_mul, ih.1, e1, ← actVB_mul, ← pow_succ']
      · rw [pow_succ', actVB_mul]
        exact GlobalTheory.PassPoly.Dpcris_stable PC ρ s _ hy
  rw [aeval_actVB PC.PD ρ g q (Nat.lt_succ_self _), aeval_actVB PC.PD ρ s q (Nat.lt_succ_self _)]
  exact Finset.sum_congr rfl fun n _ => by rw [(hpow n).1]
end GlobalTheory.InertiaChars
