-- Prove2me | Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:04.726353+00:00
-- url     : https://prove2.me/theorems/b4c6f8bd-a036-499b-81a2-ec5c668c74a6
-- title:
--   Exists Subring No Monic Factorisation Specialisation
-- statement:
--   Definitions and structural lemmas for Exists Subring No Monic Factorisation Specialisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSubringNoMonicFactorisationSpecialisation.lean

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.FactorCertificate
noncomputable def monicOf {R : Type} [CommRing R] {d m : ℕ} (v : Fin d × Fin (m + 1) → R) :
    R[X][X] :=
  X ^ d + ∑ i : Fin d, C (∑ j : Fin (m + 1), C (v (i, j)) * X ^ (j : ℕ)) * X ^ (i : ℕ)
abbrev Unk (a b m : ℕ) : Type := (Fin a × Fin (m + 1)) ⊕ (Fin b × Fin (m + 1))
noncomputable def eqn {R : Type} [CommRing R] (Ψ : R[X][X]) (a b m : ℕ) (p : ℕ × ℕ) :
    MvPolynomial (Unk a b m) R :=
  ((monicOf (fun x => (MvPolynomial.X (Sum.inl x) : MvPolynomial (Unk a b m) R)) *
    monicOf (fun x => (MvPolynomial.X (Sum.inr x) : MvPolynomial (Unk a b m) R)) -
    Ψ.map (mapRingHom MvPolynomial.C)).coeff p.1).coeff p.2
end GlobalTheory.FactorCertificate


