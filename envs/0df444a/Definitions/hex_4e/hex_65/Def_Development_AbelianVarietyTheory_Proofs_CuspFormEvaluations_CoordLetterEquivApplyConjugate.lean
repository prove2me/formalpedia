-- Prove2me | Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T02:41:27.075843+00:00
-- url     : https://prove2.me/theorems/4e65b5c1-febc-48aa-a571-95704bf94b26
-- title:
--   Coord Letter Equiv Apply Conjugate
-- statement:
--   Definitions and structural lemmas for Coord Letter Equiv Apply Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoordLetterEquivApplyConjugate.lean

import Mathlib
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjEmbRt
import Theorems.hex_b8.hex_1e.Thm_GlobalTheory_ConjugateEmbeddingSquareRoot_conjEmb_rt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
namespace GlobalTheory.Harm
section General
variable {T κ : Type*} [Fintype κ] {p q : ℕ}
end General
section Rows
variable {ι : Type*} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
open Classical in

noncomputable def halfRowEquiv (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
    (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) :
    (Σ τ : ι, Fin (dim τ)) ≃ {τ // Ψ τ} × (Fin p ⊕ Fin q) where
  toFun x := if h : Ψ x.1 then (⟨x.1, h⟩, Sum.inl (x.2.cast (hp _ h)))
    else (⟨σ x.1, (hΨ _).1 h⟩,
      Sum.inr (x.2.cast ((congrArg dim (hσ x.1)).symm.trans (hq _ ((hΨ _).1 h)))))
  invFun y := y.2.elim (fun a => ⟨y.1.1, a.cast (hp _ y.1.2).symm⟩)
    fun b => ⟨σ y.1.1, b.cast (hq _ y.1.2).symm⟩
  left_inv x := by
    by_cases h : Ψ x.1
    · beta_reduce; rw [dif_pos h]; rfl
    · beta_reduce; rw [dif_neg h]
      exact Sigma.ext (hσ _) ((Fin.heq_ext_iff (congrArg dim (hσ _))).2 rfl)
  right_inv := by
    rintro ⟨⟨τ, h⟩, a | b⟩
    · exact dif_pos h
    · have h' : ¬ Ψ (σ τ) := fun e => (hΨ τ).2 e h
      exact (dif_neg h').trans (Prod.ext (Subtype.ext (hσ τ)) rfl)
end Rows
section Coord
variable {E : Type} [Field E] {Ψ : (E →+* ℂ) → Prop} {dim : (E →+* ℂ) → ℕ}
  {p q : ℕ} (n : ℕ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (ComplexEmbedding.conjugate τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (ComplexEmbedding.conjugate τ) = q)
noncomputable def coordLetterEquiv : I2.Letter n dim ≃ Var {τ // Ψ τ} p q (Fin n) :=
  (Equiv.prodComm _ _).trans
    (((halfRowEquiv (ComplexEmbedding.involutive_conjugate E) hΨ hp hq).prodCongr
      (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
@[simp] theorem coordLetterEquiv_symm_xVar (t : {τ // Ψ τ}) (a : Fin p) (k : Fin n) :
    (coordLetterEquiv n hΨ hp hq).symm (xVar t a k) = (k, ⟨t.1, a.cast (hp _ t.2).symm⟩) := rfl
@[simp] theorem coordLetterEquiv_symm_yVar (t : {τ // Ψ τ}) (b : Fin q) (k : Fin n) :
    (coordLetterEquiv n hΨ hp hq).symm (yVar t b k) =
      (k, ⟨ComplexEmbedding.conjugate t.1, b.cast (hq _ t.2).symm⟩) := rfl
end Coord
section Host
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [NumberField E] [IsCMField E] in

@[simp] theorem conjEmb_conjEmb (τ : E →+* ℂ) : Tor.conjEmb (Tor.conjEmb τ) = τ :=
  ComplexEmbedding.involutive_conjugate E τ
abbrev HostType (H : Tor.Host E) : Type := {τ : E →+* ℂ // τ (H.rt : E) = H.rt0}
variable (H : Tor.Host E)
theorem emb_rt_sq (τ : E →+* ℂ) : τ (H.rt : E) ^ 2 = -(H.d : ℂ) := by
  have := congrArg (fun a : 𝓞 E => τ (a : E)) H.rt_sq
  simpa using this
theorem conjEmb_rt (τ : E →+* ℂ) : Tor.conjEmb τ (H.rt : E) = -τ (H.rt : E) := by
  first
  | exact @_root_.GlobalTheory.ConjugateEmbeddingSquareRoot.conjEmb_rt
  | exact _root_.GlobalTheory.ConjugateEmbeddingSquareRoot.conjEmb_rt
  | (apply _root_.GlobalTheory.ConjugateEmbeddingSquareRoot.conjEmb_rt <;> assumption)
  | (intros; apply _root_.GlobalTheory.ConjugateEmbeddingSquareRoot.conjEmb_rt <;> assumption)
  | (intros; apply @_root_.GlobalTheory.ConjugateEmbeddingSquareRoot.conjEmb_rt <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.ConjugateEmbeddingSquareRoot.conjEmb_rt ..)
theorem not_mem_hostType_iff (τ : E →+* ℂ) :
    ¬ τ (H.rt : E) = H.rt0 ↔ Tor.conjEmb τ (H.rt : E) = H.rt0 := by
  rw [conjEmb_rt]
  have h := (emb_rt_sq H τ).trans H.sqrt_neg_disc_sq.symm
  constructor
  · intro hne
    rw [(sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_left hne, neg_neg]
  · intro h1 h2
    have h0 : H.rt0 = 0 := by linear_combination (-1 / 2 : ℂ) * (h1 + h2)
    have := H.sqrt_neg_disc_sq
    rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero, Nat.cast_eq_zero] at this
    exact H.d_prime.ne_zero this
variable {H} (D : Tor.Datum H)
theorem mult_of_mem {τ : E →+* ℂ} (h : τ (H.rt : E) = H.rt0) : D.mult τ = D.p := if_pos h
theorem mult_conjEmb_of_mem {τ : E →+* ℂ} (h : τ (H.rt : E) = H.rt0) :
    D.mult (Tor.conjEmb τ) = D.q := if_neg fun e => (not_mem_hostType_iff H τ).2 e h
variable (n : ℕ)
def letterCoordEquiv : Tor.Letter D n ≃ I2.Letter n D.mult where
  toFun x := (x.1.2.2, ⟨x.1.1, ⟨x.1.2.1, x.2⟩⟩)
  invFun y := Tor.letter y.2.1 y.2.2.1 y.1 y.2.2.2
  left_inv _ := rfl
  right_inv _ := rfl
noncomputable def letterEquiv : Tor.Letter D n ≃ Var (HostType H) D.p D.q (Fin n) :=
  (letterCoordEquiv D n).trans (coordLetterEquiv n (not_mem_hostType_iff H)
    (fun _ => mult_of_mem D) fun _ => mult_conjEmb_of_mem D)
variable {D n}
def datumRow (D : Tor.Datum H) (t : HostType H) : Fin D.p ⊕ Fin D.q → (E →+* ℂ) × ℕ :=
  Sum.elim (fun a => (t.1, a.1)) fun b => (Tor.conjEmb t.1, b.1)
end Host
end GlobalTheory.Harm


