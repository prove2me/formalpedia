-- Prove2me | solution 2 for GlobalTheory.T.finite_group_scheme_sum_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:33.546631+00:00
-- url     : https://prove2.me/submissions/a63a060c-a3f4-4daa-8e1b-6509813772e9

import Mathlib
import Definitions.hex_ba.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteGroupSchemeSumExtension
import Mathlib
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
import Definitions.hex_91.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteGroupSchemeSumExtensionStatement
import Theorems.hex_dd.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_exists_gen_normalised
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {M : LB X}, M.IsLB → ∀ {K : Type} [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ (xl : Sp K ⟶ X) (A : FG M (Sp K)), (∀ (U : Type) [CommGroup U] (h : (Sp K ⟶ X) → U), A.sum U h = (h xl ^ n)⁻¹) → ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (e : FG M (Sp K')), (∀ (U : Type) [CommGroup U] (h : (Sp K' ⟶ X) → U), e.sum U h = h (spMap (algebraMap K K') ≫ xl)) ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp K') (z : Z) (J), Good M z J → e.v r z J ^ n * A.v (r ≫ spMap (algebraMap K K')) z J = 1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.Transl.exists_gen_normalised | exact GlobalTheory.CompanionTheory.Ar.Sl.Transl.exists_gen_normalised | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.Transl.exists_gen_normalised <;> assumption)
end _root_.GlobalTheory.T
