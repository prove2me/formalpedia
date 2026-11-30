-- Prove2me | Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T19:57:06.399251+00:00
-- url     : https://prove2.me/theorems/6c0df524-8542-551f-89fa-f0140494a804
-- title:
--   Mem Perp Span Iff
-- statement:
--   Definitions and structural lemmas for Mem Perp Span Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean

import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
def omP (f f' : Fin (r + 1) → V) : V := Ring.inverse (H.Dl f f' (r + 1)) • H.om' f f'
def omQ (f f' : Fin (r + 1) → V) : V := M.L.cj (Ring.inverse (H.Dl f f' (r + 1))) • H.om f f'
theorem h_X_perp (f : Fin (r + 1) → V) (v : V) (hv : v ∈ H.perp (H.X f)) (x : V) (hx : x ∈ H.X f) :
    H.h x v = 0 := by
  rw [H.h_herm v x, hv x hx, map_zero]
def coordW (f : Fin (r + 1) → V) (v v' : V) (hv : v ∈ H.perp (H.X f)) (hv' : v' ∈ H.perp (H.X f)) :
    H.Wb f →ₗ[E] E × E :=
  Submodule.liftQ _ (((hLm H v).prod (hLm H v')).comp (H.perp (H.X f)).subtype) (by
    intro x hx
    rw [Submodule.mem_comap] at hx
    rw [LinearMap.mem_ker]
    exact Prod.ext (h_X_perp H f v hv _ hx) (h_X_perp H f v' hv' _ hx))
end Formalism.L2.SG.LocalCountModules.LocCntCommon


