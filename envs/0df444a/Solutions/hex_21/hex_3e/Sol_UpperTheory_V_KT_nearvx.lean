-- Prove2me | solution 1 for UpperTheory.V.KT.nearvx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:10:21.862004+00:00
-- url     : https://prove2.me/submissions/8c0099f8-1e18-48c2-b02f-47886089732f

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_e7.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_FiniteSubfamilySpansDual
import Definitions.hex_6e.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvec
import Definitions.hex_9e.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cardsub
import Definitions.hex_d9.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvx
import Theorems.hex_a9.hex_2b.Thm_UpperTheory_V_KT_cardsub
import Theorems.hex_bb.hex_fd.Thm_UpperTheory_V_KT_nearvec
import Theorems.hex_4a.hex_ca.Thm_UpperTheory_V_KT_vxdet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder
namespace UpperTheory.V.KT
theorem _root_.solution :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (A : Matrix (Fin N) (Fin N) (𝓞 L)), A.det ≠ 0 →
    (nearVx A).Finite ∧ (nearVx A).ncard ≤ ((2 * RR L N + 1) ^ dd L N + 1) ^ (dd L N * N) := by
  intro L _ _ _ N A hA
  choose f hf1 hf2 hf3 using vxdet L N
  obtain ⟨hfin, hcard⟩ := nearvec L N A hA
  obtain ⟨h1, h2⟩ := cardsub (Lat L N) (nearVec A) (dd L N * N) hfin
  have hinj : Function.Injective f := fun v w e =>
    Subtype.ext (hf3 w v.1 (fun y hy => hf2 v y (e ▸ hy)))
  have hmap : ∀ v ∈ nearVx A, f v ∈
      {M : Finset (Lat L N) | (↑M : Set (Lat L N)) ⊆ nearVec A ∧ M.card ≤ dd L N * N} := by
    intro v hv
    refine ⟨fun y hy => ⟨v.1, ?_, hv, hf2 v y hy⟩, hf1 v⟩
    have := v.2.1
    rwa [poly_qc] at this
  refine ⟨Set.Finite.of_injOn hmap hinj.injOn h1, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn f hmap hinj.injOn h1).trans (h2.trans ?_)
  exact Nat.pow_le_pow_left (Nat.succ_le_succ hcard) _
end UpperTheory.V.KT
