-- Prove2me | Definitions.hex_67.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_IntegrableTens
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_IntegrableTens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:46:58.265058+00:00
-- url     : https://prove2.me/theorems/6744a4a0-d018-597c-9e8f-78ca6567fec5
-- title:
--   Integrable Tens
-- statement:
--   Definitions and structural lemmas for Integrable Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/IntegrableTens.lean

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
namespace PositivityTheory.Rg.BcB.CG
namespace prime_not_mem_section_base_place
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
def evV (v : InfinitePlace E) : Cinf E →+* ℂ := Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) v
def uAt (v : InfinitePlace E) (k : Kinf E n) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨(k : Matrix (Fin n) (Fin n) (Cinf E)).map (evV v), by
    rw [Matrix.mem_unitaryGroup_iff]
    have h := Matrix.mem_unitaryGroup_iff.1 k.2
    have e : star ((k : Matrix (Fin n) (Fin n) (Cinf E)).map (evV v)) =
        (star (k : Matrix (Fin n) (Fin n) (Cinf E))).map (evV v) := by
      ext i j; rfl
    rw [e, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]⟩
def coef (M : Mods E n) (I L : IxA M) (k : Kinf E n) : ℂ := ∏ v, ent (M v) ((M v).ρ (uAt v k⁻¹)) (I v) (L v)
def Wsp (M : Mods E n) : Submodule ℂ (Kinf E n → ℂ) :=
  Submodule.span ℂ (Set.range fun p : IxA M × IxA M => coef M p.1 p.2)
end prime_not_mem_section_base_place
end PositivityTheory.Rg.BcB.CG
end


