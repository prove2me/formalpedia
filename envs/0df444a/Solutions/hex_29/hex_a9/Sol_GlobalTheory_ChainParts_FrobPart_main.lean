-- Prove2me | solution 1 for GlobalTheory.ChainParts.FrobPart.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:11:25.232575+00:00
-- url     : https://prove2.me/submissions/7c987e1b-1e92-4547-b007-e297876606ba

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_34.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFrobeniusLiftCompat
import Theorems.hex_ac.hex_97.Thm_GlobalTheory_ChainParts_FrobPart_nonempty_kernel_iso
import Theorems.hex_f9.hex_4f.Thm_GlobalTheory_ChainParts_FrobPart_map_smulHom
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_ChainParts_FrobPart_smulHom_p
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_82.hex_f8.Thm_P2M_GlobalTheory_ChainPts_Examples__additive_frobFun_c1f03151c93a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.FrobPart
namespace GlobalTheory.ChainParts.FrobPart
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] {B : Vert.Model O} {Λ : Type} [CommRing Λ] (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) {n : ℕ} (c c' : Fin n → Γ(B.X, ⊤)) (a : Fin n → Λ) (hc : ∀ k, ∃ v : Γ(B.X, ⊤), c' k = c k ^ p + p * v) (hidem : ∀ M : AM B Λ, IsAdd M → eA M c a ≫ eA M c a = eA M c a) (M : AM B Λ) (hM : IsAdd M), Nonempty ((partF c' a).obj (frobA p h M) ≅ (frobFun p h).obj ((partF c a).obj M)) := by
  intro O _ _ _ p _ _ _ B Λ _ h n c c' a hc hidem M hM
  haveI := Examples₂.additive_frobFun p h
  refine nonempty_kernel_iso (frobFun p h) (eA M c a) (hidem M hM) (eA (frobA p h M) c' a) ?_
  unfold eA
  rw [Functor.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨v, hv⟩ := hc k
  have e : smulHom ((frobFun p h).obj M.V) (c' k) = smulHom _ (c k ^ p) := by
    rw [hv, smulHom_add, smulHom_mul, smulHom_p, comp_zero, add_zero]
  rw [Functor.map_comp, map_smulHom, ← e]
  rfl
end GlobalTheory.ChainParts.FrobPart
