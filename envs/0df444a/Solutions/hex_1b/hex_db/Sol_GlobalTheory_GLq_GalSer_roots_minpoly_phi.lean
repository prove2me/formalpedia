-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.roots_minpoly_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:25:41.296704+00:00
-- url     : https://prove2.me/submissions/526e59f5-07f7-4839-84de-11eddb4094b8

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_35.hex_84.Thm_GlobalTheory_GLq_GalSer_phi_injective
import Theorems.hex_0b.hex_d1.Thm_GlobalTheory_GLq_GalSer_phi_gal
import Theorems.hex_b8.hex_0b.Thm_GlobalTheory_GLq_GalSer_mem_roots_minpoly
import Theorems.hex_9b.hex_70.Thm_GlobalTheory_GLq_GalSer_nodup_minpoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.GalSer
theorem _root_.solution (L : LabelDatum g) (τ : ℂ ≃+* ℂ) (x : Fbar g) :
    rootsBar (minpoly (ZMod g) (phi L τ x)) = (rootsBar (minpoly (ZMod g) x)).map (phi L τ) := by
  rw [Multiset.Nodup.ext (nodup_minpoly _) ((nodup_minpoly x).map (phi_injective L τ))]
  intro y
  rw [mem_roots_minpoly, Multiset.mem_map]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s x, mem_roots_minpoly.2 ⟨s, rfl⟩, phi_gal L τ s x⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, rfl⟩ := mem_roots_minpoly.1 hz
    exact ⟨s, (phi_gal L τ s x).symm⟩
end GlobalTheory.GLq.GalSer
