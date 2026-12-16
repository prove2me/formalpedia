-- Prove2me | Definitions.hex_1c.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecOfF
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecOfF
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:37:56.403653+00:00
-- url     : https://prove2.me/theorems/1c5d74b4-0b9d-518e-a822-e1280c3bd688
-- title:
--   Spec Of F
-- statement:
--   Definitions and structural lemmas for Spec Of F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/SpecOfF.lean

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
import Definitions.hex_85.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_VanForms
import Definitions.hex_e0.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_VanPairs
import Definitions.hex_e8.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_CuspIdeal
import Definitions.hex_09.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_PolySupp
import Definitions.hex_a4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ClsMove
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevelStatement
import Definitions.hex_71.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_CommOfOpen
import Definitions.hex_c5.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecAlg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Polynomial GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCx GlobalTheory.LKDef GlobalTheory.RootSumWeights GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open UpperTheory.Gal.CertificateRingHomMap (wop wmul)
open UpperTheory.Gal.LocalSmoothExtension
open Formalism.UG (Hecke)
open scoped TensorProduct Classical
namespace UpperTheory.Gal.Spc
section Abstract
variable {H : Type} [Group H] {K : Subgroup H} {M : Type} [AddCommGroup M] [Module ℂ M]
  {T : (H → ℂ) → Module.End ℂ M} {J : Type}
end Abstract
def SpecOfF : Prop := ForPlaces fun p _ G Lv C R => Finite (DFCls G) →
  ∀ (D : Datum p) (L : GlobalTheory.LKGeo.Link D G) (lam : (D.F →+* ℂ) → Fin G.n → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ξ : Representation ℂ (G.Cˣ × ℚˣ) V), IsWt L lam ξ →
    ∀ (J : Type) (ψ : J → G.GAf → ℂ) (θ : J → ℂ) (e u u' : G.GAf → ℂ),
    (∀ j, ψ j ∈ Hecke ℂ Lv.K.toSubgroup) → e ∈ Hecke ℂ Lv.K.toSubgroup → u ∈ Hecke ℂ Lv.K.toSubgroup →
    u' ∈ Hecke ℂ Lv.K.toSubgroup → Rel (Formalism.UG.conv Lv.K.toSubgroup) ψ e u u' → C e →
    (∀ n : ℕ, 1 ≤ n → ∃ A : Set G.GAf, (∀ g ∈ A, R g ∧ RegAf G g) ∧ (∀ j a, ψ j a ≠ 0 → ∀ g ∈ A, a * g ∈ A) ∧
      ∀ g, powFn Lv.K.toSubgroup u e n g ≠ 0 → g ∈ A) →
    HasEig G ξ Lv.K.toSubgroup ψ θ e → ∃ n : ℕ, 1 ≤ n ∧ Spec L lam Lv.K.toSubgroup ψ θ (powFn Lv.K.toSubgroup u e n)
end UpperTheory.Gal.Spc


