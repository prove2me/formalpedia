-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.inOUP_ext
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:38:01.635652+00:00
-- url     : https://prove2.me/submissions/f8950c5c-3614-4a4b-929d-7d28a40c863c

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution (B : VerifierBase) {L1 L2 : Lang} (heq : ∀ x, L1 x ↔ L2 x) (h : InOUP B L1) :
    InOUP B L2 := by
  rcases h with ⟨p, V, w, hp, hV, hlen, hcomp, hsound⟩
  exact ⟨p, V, w, hp, hV, hlen,
    fun x hx => hcomp x ((heq x).mpr hx),
    fun x u hu hacc => let ⟨h1, h2⟩ := hsound x u hu hacc; ⟨(heq x).mp h1, h2⟩⟩
