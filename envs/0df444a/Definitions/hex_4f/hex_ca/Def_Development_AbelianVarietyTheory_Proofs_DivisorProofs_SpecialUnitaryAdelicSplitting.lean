-- Prove2me | Definitions.hex_4f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplitting
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplitting
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T21:47:03.395559+00:00
-- url     : https://prove2.me/theorems/4fca0f48-05b3-5c53-aa48-81e0b94ed443
-- title:
--   Special Unitary Adelic Splitting
-- statement:
--   Definitions and structural lemmas for Special Unitary Adelic Splitting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryAdelicSplitting.lean

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
namespace GlobalTheory.TamUnf
def restrictProd {G A B : Type} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] (e : G ≃ₜ* A × B) (S : Subgroup G) (SA : Subgroup A) (SB : Subgroup B)
    (h : ∀ g, g ∈ S ↔ (e g).1 ∈ SA ∧ (e g).2 ∈ SB) : S ≃ₜ* SA × SB where
  toFun g := (⟨(e g.1).1, ((h _).1 g.2).1⟩, ⟨(e g.1).2, ((h _).1 g.2).2⟩)
  invFun p := ⟨e.symm (p.1.1, p.2.1), (h _).2 (by rw [e.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩)⟩
  left_inv g := Subtype.ext (e.symm_apply_apply g.1)
  right_inv p := Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _)))
    (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _)))
  map_mul' a b := Prod.ext (Subtype.ext (congrArg Prod.fst (map_mul e a.1 b.1)))
    (Subtype.ext (congrArg Prod.snd (map_mul e a.1 b.1)))
  continuous_toFun := Continuous.prodMk
    (Continuous.subtype_mk (continuous_fst.comp (e.continuous.comp continuous_subtype_val)) _)
    (Continuous.subtype_mk (continuous_snd.comp (e.continuous.comp continuous_subtype_val)) _)
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))) _
end GlobalTheory.TamUnf


