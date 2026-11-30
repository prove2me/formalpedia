-- Prove2me | Definitions.hex_06.hex_ec.Def_HKOT23Verified_HKOT23LocalMomentFeatures
-- name    : HKOT23Verified_HKOT23LocalMomentFeatures
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:23:17.088127+00:00
-- url     : https://prove2.me/theorems/06ec475a-886f-491b-9cf9-fadfa8970b6f
-- title:
--   Polynomial local-moment feature space
-- statement:
--   For d-dimensional local matrices and a moment cutoff t, the feature index consists of two exponent-count functions on the d² matrix positions, each taking values from zero through t. A feature is the corresponding monomial in the entries and conjugate entries. The bundle also records counts associated to products of entries. For fixed d=4 this feature space has polynomial dimension in t; no probabilistic approximation is built into the definition.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH

/-- Exponent-count features for a fixed local matrix dimension. For d=4,
there are (t+1)^32 complex features, polynomial in the moment order. -/
abbrev LocalFeatureIndex (d t : ℕ) :=
  ((Fin d × Fin d) → Fin (t+1)) × ((Fin d × Fin d) → Fin (t+1))

noncomputable def localMomentFeatures (d t : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    LocalFeatureIndex d t → ℂ := fun e =>
  (∏ a : Fin d × Fin d, (A a.1 a.2)^(e.1 a:ℕ))*
    ∏ a : Fin d × Fin d, (star (A a.1 a.2))^(e.2 a:ℕ)





noncomputable def monomialCounts {A : Type*} [Fintype A] [DecidableEq A]
    {r t : ℕ} (hr : r ≤ t) (indices : Fin r → A) : A → Fin (t+1) := fun a =>
  ⟨(Finset.univ.filter (fun q => indices q=a)).card,by
    have h := Finset.card_le_card (Finset.filter_subset (fun q => indices q=a) Finset.univ)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    omega⟩







end HKOT23.BHH

end


