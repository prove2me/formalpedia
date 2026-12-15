-- Prove2me | solution 1 for Erdos881.IsAsymptoticAddBasisOfOrder.mono
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:30:26.50867+00:00
-- url     : https://prove2.me/submissions/99dd4086-7b8a-4dbe-917e-3bea6124c3e9

import Mathlib
import Definitions.hex_0a.hex_d2.Def_E881_Basic

section
open Filter

namespace Erdos881

lemma IsSumOf.mono {A A' : Set ℕ} {k n : ℕ} (h : A ⊆ A') (hn : IsSumOf A k n) :
    IsSumOf A' k n := by
  obtain ⟨f, hf, rfl⟩ := hn
  exact ⟨f, fun i => h (hf i), rfl⟩

end Erdos881
end

open Filter
open Erdos881
theorem solution {A A' : Set ℕ} {k : ℕ} (h : A ⊆ A')
    (hA : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A' k :=
  Filter.Eventually.mono hA fun _ hn => IsSumOf.mono h hn
