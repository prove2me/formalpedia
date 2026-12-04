-- Prove2me | solution 1 for CrystallineSemistableComparison.B.resLe_cx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:32.599589+00:00
-- url     : https://prove2.me/submissions/1c0c823c-e081-470d-a1e9-2e20bbf1c7aa

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_0a.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FResLe
import Theorems.hex_ef.hex_5e.Thm_CrystallineSemistableComparison_B_resLe_succ
import Theorems.hex_4b.hex_7a.Thm_CrystallineSemistableComparison_B_resLe_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
theorem _root_.solution {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} (φ : Cx.Hom K L (RingHom.id R))
    {M : Type u''} [AddCommGroup M] [Module R M] (ε : M →ₗ[R] K.X 0) (hK : K.ResUpTo 1 ε) (s : R) :
    L.ResUpTo s (φ.f 0 ∘ₗ ε) ↔ ∀ n, UpTo s (φ.mapH n) := by
  have hd : ∀ x, L.d 0 ((φ.f 0 ∘ₗ ε) x) = 0 := fun x => by
    change L.d 0 (φ.f 0 (ε x)) = 0
    rw [φ.comm, hK.1, map_zero]
  constructor
  · rintro ⟨-, hi, he, hn⟩ n
    cases n with
    | zero => exact (resLe_zero φ ε hK s).2 ⟨hi, he⟩
    | succ n => exact (resLe_succ φ n (hK.2.2.2 n) s).2 (hn n)
  · intro h
    obtain ⟨hi, he⟩ := (resLe_zero φ ε hK s).1 (h 0)
    exact ⟨hd, hi, he, fun n => (resLe_succ φ n (hK.2.2.2 n) s).1 (h (n + 1))⟩
end CrystallineSemistableComparison.B
