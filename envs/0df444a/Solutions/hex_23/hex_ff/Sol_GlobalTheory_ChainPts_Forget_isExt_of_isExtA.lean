-- Prove2me | solution 1 for GlobalTheory.ChainPts.Forget.isExt_of_isExtA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:36:58.887931+00:00
-- url     : https://prove2.me/submissions/c7f8d4ee-56ed-43de-af78-5ebc3735d5f9

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_af.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPtsWStOfEqChainSt
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Forget
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime]
  {B : Vert.Model O} {Λ : Type} [CommRing Λ]
namespace GlobalTheory.ChainPts.Forget
theorem _root_.solution {F₁ F₂ F₃ : AM B Λ} {G₁ G₂ G₃ : B.X.Modules} (h : IsExtA F₁ F₂ F₃) (e₁ : F₁.V ≅ G₁)
    (e₂ : F₂.V ≅ G₂) (e₃ : F₃.V ≅ G₃) : IsExt G₁ G₂ G₃ := by
  obtain ⟨S, hS, ⟨f₁⟩, ⟨f₂⟩, ⟨f₃⟩⟩ := h
  exact ⟨S.map (Action.forget _ Λ), hS.map_of_exact _, ⟨(Action.forget _ Λ).mapIso f₁ ≪≫ e₁⟩,
    ⟨(Action.forget _ Λ).mapIso f₂ ≪≫ e₂⟩, ⟨(Action.forget _ Λ).mapIso f₃ ≪≫ e₃⟩⟩
end GlobalTheory.ChainPts.Forget
