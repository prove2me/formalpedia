-- Prove2me | solution 1 for GlobalTheory.Tow.isLevDat_halfLatInd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:45.931346+00:00
-- url     : https://prove2.me/submissions/4c976000-b0d4-4940-8333-4a999b05ce9b

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CompIntField
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsLevDatHalfLatInd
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.NX
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {E : ExpSet D} {N : ℕ} {e : AE D} (P1 : Finset (Formalism.L2.DIV.Pl D.host.E))
    (hP : ∀ L ∈ P1, ((N : ℕ) : 𝓞 D.host.E) ∈ L.asIdeal) (he : IsIdemSum e (E.Pg ∪ E.Pd ∪ P1)) :
    IsLevDat E N e (halfLatInd E e) := by
  exact {
    idem := ⟨P1, hP, he⟩
    supp x hx := by
      by_contra h
      exact hx (if_neg h)
    inv u hu hu' x := by
      have hm : modN E N • u ∈ halfLat E e := nsmul_mem (show u ∈ halfLat E e from ⟨hu, hu'⟩) _
      have : x + modN E N • u ∈ halfLat E e ↔ x ∈ halfLat E e := AddSubgroup.add_mem_cancel_right _ hm
      show (if x + modN E N • u ∈ halfLat E e then (1 : ℂ) else 0) = if x ∈ halfLat E e then 1 else 0
      simp only [this] }
