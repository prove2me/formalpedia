-- Prove2me | solution 1 for GlobalTheory.HL.CoordInnerSnd.inn_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:41.155593+00:00
-- url     : https://prove2.me/submissions/443225cc-fa37-4192-ad26-fd811b9e5481

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_eq
import Theorems.hex_86.hex_15.Thm_GlobalTheory_HL_CoordInnerSnd_mem_pre
import Theorems.hex_19.hex_84.Thm_GlobalTheory_HL_CoordInnerSnd_mem_inn
import Theorems.hex_a7.hex_58.Thm_GlobalTheory_HL_CoordUnip_mem_X
import Theorems.hex_e9.hex_83.Thm_GlobalTheory_HL_CoordUnip_mem_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
variable {P : LocNG.FPair H r} {S : Frames M.L r k} (c : Coord P S)
variable (g : Fin (r + 1) → S.V) (gs : Fin r → S.V)
namespace GlobalTheory.HL.CoordInnerSnd
theorem _root_.solution (hg : ∀ a, g a = c.e (Fr.f a)) (A : Submodule M.L.O S.V) (hA : S.IsInner g gs A) :
    ∃ L, A = c.inn Fr.f L := by
  refine ⟨((A.comap ((c.e : V →ₗ[E] S.V).restrictScalars M.L.O)).comap
    ((H.perp (H.X Fr.f)).subtype.restrictScalars M.L.O)).map ((H.mkW Fr.f).restrictScalars M.L.O), ?_⟩
  ext v
  obtain ⟨v, rfl⟩ := c.e.surjective v
  rw [mem_inn, mem_pre]
  constructor
  · intro hv
    exact ⟨(CoordUnip.mem_perp S c.e Fr g c.h_eq hg v).2 (hA.2.1 _ hv), _, hv, rfl⟩
  · rintro ⟨hv, y, hy, hyv⟩
    have h1 : (y : V) - v ∈ H.X Fr.f := (mkW_eq Fr y ⟨v, hv⟩).1 hyv
    have h2 := hA.1 _ ((CoordUnip.mem_X S c.e Fr g hg _).1 h1)
    have h3 : c.e y ∈ A := hy
    have h4 := A.sub_mem h3 h2
    rwa [map_sub, sub_sub_cancel] at h4
end GlobalTheory.HL.CoordInnerSnd
