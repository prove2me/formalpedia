-- Prove2me | solution 1 for UpperTheory.V.Ws.Tower.Next.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:54.844405+00:00
-- url     : https://prove2.me/submissions/23e12944-7ea5-4c8e-be3b-d77aaebaad79

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : UpperTheory.V.HV.Coef l}
namespace UpperTheory.V.Ws
namespace Tower.Next
theorem _root_.solution {D : Raw Ω c} {T : Tower D} {W : Finset ℕ} {N : Set (G T.F Ω)} (h : T.Next W N) : N ⊆ (T.fr W).N := by
  obtain ⟨W', h1, -, rfl⟩ := h
  rintro g ⟨A, hA, hg⟩
  exact ⟨A, fun p hp => hA p (Finset.insert_subset_insert _ h1 hp), hg⟩
end Tower.Next
end UpperTheory.V.Ws
