-- Prove2me | Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
-- name    : Section5Verified_HermiteTaggedPreparation
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-07T10:46:10.994493+00:00
-- url     : https://prove2.me/theorems/7a737160-e895-5d35-93eb-c8ecb4863dba
-- title:
--   Tagged Hermite preparation interface
-- statement:
--   The clean input stores the selected degree on the first register. The successful output slice keeps the degree and sample registers and sets the workspace to zero. A tag-preserving circuit has no matrix entries between distinct degree registers.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Thm49Primitives
set_option autoImplicit false

namespace QuantumLTF.Membership.Supplement

/-- Degree in the first register, and a zero sample register and workspace. -/
noncomputable def qhtTagInput (q a k : ℕ) : EuclideanSpace ℂ (Qubits (q+(q+a))) :=
  ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))

/-- The selected degree and zero-work slice of the output space. -/
noncomputable def qhtTagOutput (q a k : ℕ) (u : EuclideanSpace ℂ (Qubits q)) :
    EuclideanSpace ℂ (Qubits (q+(q+a))) :=
  WithLp.toLp 2 fun z =>
    if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
      u (fun j => z (Fin.natAdd q (j.castAdd a)))
    else 0

/-- The degree projector is read-only throughout the preparatory unitary. -/
def qhtPreservesTag {q a : ℕ} (C : Circuit gates12 (q+(q+a))) : Prop :=
  ∀ y z : Qubits (q+(q+a)),
      y ∘ Fin.castAddEmb (q+a) ≠ z ∘ Fin.castAddEmb (q+a) → C.unitary y z = 0

/-- Samples of the successful branch, with the work bits set to zero. -/
noncomputable def qhtGoodSamples {q a : ℕ} (C : Circuit gates12 (q+(q+a))) (k : ℕ) :
    EuclideanSpace ℂ (Qubits q) :=
  WithLp.toLp 2 fun x =>
    act C.unitary (qhtTagInput q a k)
      (Fin.append (natToBits q k) (Fin.append x (fun _ : Fin a => false)))

end QuantumLTF.Membership.Supplement


