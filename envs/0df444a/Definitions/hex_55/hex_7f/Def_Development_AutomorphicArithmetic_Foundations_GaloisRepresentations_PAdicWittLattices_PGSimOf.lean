-- Prove2me | Definitions.hex_55.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PGSimOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PGSimOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:43:12.78348+00:00
-- url     : https://prove2.me/theorems/557fb37c-1349-5a42-bd6d-ed954cc80493
-- title:
--   PGSim Of
-- statement:
--   Definitions and structural lemmas for PGSim Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PGSimOf.lean

import Definitions.hex_e5.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
import Definitions.hex_94.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntIntCast
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_06.hex_fb.Thm_GlobalTheory_AdelicSim_inj
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_ConstLie_Tr_inj
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_FlagBundle_tower
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (Lv IsTrans Integ KS Mem FEt KSEx KSNice)
open GlobalTheory GlobalTheory.HeckeApprox UpperTheory.Lev
open scoped TensorProduct
universe u
set_option autoImplicit false
namespace UpperTheory.Gal.G3.GSimGlue
variable {G : GDatum}
structure Sys (G : GDatum) (p : ℕ) (h : ℕ → G.La →+ G.La) (w : ℕ → ℤ) : Prop where
  lin : ∀ a : ℕ, 0 < a → a.Coprime p → ∀ (c : G.O) x, MN a (h a (c • x)) (c • h a x)
  tower : ∀ a b : ℕ, 0 < a → 0 < b → (a * b).Coprime p → ∀ x, MN a (h (a * b) x) (h a x)
  wtower : ∀ a b : ℕ, 0 < a → 0 < b → (a * b).Coprime p → (a : ℤ) ∣ w (a * b) - w a
  cop : ∀ a : ℕ, 0 < a → a.Coprime p → IsCoprime (w a) (a : ℤ)
  isom : ∀ a : ℕ, 0 < a → a.Coprime p → ∀ x y, (a : ℤ) ∣ G.EF (h a x) (h a y) - w a * G.EF x y
  inj : ∀ a : ℕ, 0 < a → a.Coprime p → ∀ x, MN a (h a x) 0 → MN a x 0
  surj : ∀ a : ℕ, 0 < a → a.Coprime p → ∀ y, ∃ x, MN a (h a x) y
end UpperTheory.Gal.G3.GSimGlue


