-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.coordW_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:45.436051+00:00
-- url     : https://prove2.me/submissions/af12ce5c-ff5c-4655-bd8c-106bd7986761

import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
import Theorems.hex_cd.hex_4c.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_coordW_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution {f₁ f₂ : Fin (r + 1) → V} (φ : H.Wb f₁ ≃ₗ[E] H.Wb f₂) (hφ : H.IsIsomW φ)
    (v₁ v₁' v₂ v₂' : V) (h₁ : v₁ ∈ H.perp (H.X f₁)) (h₁' : v₁' ∈ H.perp (H.X f₁))
    (h₂ : v₂ ∈ H.perp (H.X f₂)) (h₂' : v₂' ∈ H.perp (H.X f₂))
    (e : φ (H.mkW f₁ ⟨v₁, h₁⟩) = H.mkW f₂ ⟨v₂, h₂⟩) (e' : φ (H.mkW f₁ ⟨v₁', h₁'⟩) = H.mkW f₂ ⟨v₂', h₂'⟩)
    (w : H.Wb f₁) : coordW H f₂ v₂ v₂' h₂ h₂' (φ w) = coordW H f₁ v₁ v₁' h₁ h₁' w := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ w
  obtain ⟨x₂, hx₂⟩ := Submodule.mkQ_surjective _ (φ (H.mkW f₁ x))
  have hx₂' : φ (H.mkW f₁ x) = H.mkW f₂ x₂ := hx₂.symm
  change coordW H f₂ v₂ v₂' h₂ h₂' (φ (H.mkW f₁ x)) = coordW H f₁ v₁ v₁' h₁ h₁' (H.mkW f₁ x)
  rw [hx₂', coordW_mk, coordW_mk]
  exact Prod.ext (hφ x ⟨v₁, h₁⟩ x₂ ⟨v₂, h₂⟩ hx₂' e) (hφ x ⟨v₁', h₁'⟩ x₂ ⟨v₂', h₂'⟩ hx₂' e')
end Formalism.L2.SG.LocalCountModules.LocCntCommon
