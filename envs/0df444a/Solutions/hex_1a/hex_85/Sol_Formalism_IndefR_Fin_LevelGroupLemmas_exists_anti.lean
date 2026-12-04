-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.exists_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:50.48221+00:00
-- url     : https://prove2.me/submissions/2177ae85-fc8c-4a1c-915e-c3b28d172e66

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution :
    ∃ ω : D.host.E, ω ≠ 0 ∧ star ω = -ω ∧ ∃ d : D.host.F, algebraMap D.host.F D.host.E d = ω * ω := by
  have hx : ∃ x : D.host.E, star x ≠ x := by
    by_contra hno
    push Not at hno
    have hsurj : Function.Surjective (Algebra.linearMap D.host.F D.host.E) := by
      intro a
      obtain ⟨f, hf⟩ := (D.sp.cm.fixed a).1 (hno a)
      exact ⟨f, hf⟩
    have hinj : Function.Injective (Algebra.linearMap D.host.F D.host.E) := (algebraMap D.host.F D.host.E).injective
    have h1 := (LinearEquiv.ofBijective (Algebra.linearMap D.host.F D.host.E) ⟨hinj, hsurj⟩).finrank_eq
    rw [Module.finrank_self, D.sp.cm.deg2] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨x, hx⟩ := hx
  refine ⟨x - star x, sub_ne_zero.2 (Ne.symm hx), by rw [star_sub, star_star, neg_sub], ?_⟩
  have hfix : star ((x - star x) * (x - star x)) = (x - star x) * (x - star x) := by
    rw [star_mul, star_sub, star_star]; ring
  obtain ⟨d, hd⟩ := (D.sp.cm.fixed _).1 hfix
  exact ⟨d, hd⟩
end Formalism.IndefR.Fin.LevelGroupLemmas
