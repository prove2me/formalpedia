-- Prove2me | solution 1 for Formalism.L2.Col.fi_iff_FiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:02:42.900485+00:00
-- url     : https://prove2.me/submissions/0abff836-d671-4959-b0d1-ad8cfcbd4892

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_7f.hex_7b.Thm_Formalism_L2_Col_GSD_Ev_mem_Fi_of_invAt
import Theorems.hex_e4.hex_b0.Thm_Formalism_L2_Col_adOf_mem
import Theorems.hex_ba.hex_92.Thm_Formalism_L2_Col_invAt_of_adForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {n : ℕ} [NeZero n] {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (hc : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (lam : X.Tau → DomWeight n) (Lf : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
  (c₀ : DiaG X.E ST) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
  (L : StepLevel X.F X.E hc.sig (1 : Matrix (Fin n) (Fin n) X.E) T f bad)
variable {L}
namespace Formalism.L2.Col
theorem _root_.solution (hOk : (formGSD (roundPk X lam Lf) Λ).Ok) (hS : DecoPtSurj hc n ST SG) (hL : IsLevOf hc σ₀ Λ L (ST := ST))
    (φ : (formGSD (roundPk X lam Lf) Λ).Cl → FrS X σ₀ n → ℂ) :
    φ ∈ (roundEv σ₀ hσ lam Lf Λ).Fi ↔
      φ ∈ FiC L (embAt σ₀ X.emb) lam
        (fun c => ptOfD hc n ST SG c₀ ((formGSD (roundPk X lam Lf) Λ).outSec.rep c)) := by
  constructor
  · intro h
    refine (Submodule.span_le.2 ?_ : (roundEv σ₀ hσ lam Lf Λ).Fi ≤ _) h
    rintro _ ⟨x, rfl⟩
    refine ⟨adOf hc σ₀ hσ lam Lf Λ c₀ x, adOf_mem hc σ₀ hσ lam Lf Λ c₀ hL x, ?_⟩
    funext c
    show (roundEv σ₀ hσ lam Lf Λ).ev ((x : DecoSet X.E n ST SG → _) (decoOfD n ST SG c₀
      (ptOfD hc n ST SG c₀ ((formGSD (roundPk X lam Lf) Λ).outSec.rep c) : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)))) = _
    rw [decoOfD_ptOfD hc n ST SG hS c₀]
    rfl
  · rintro ⟨g, hg, rfl⟩
    exact (roundEv σ₀ hσ lam Lf Λ).mem_Fi_of_invAt hOk (invAt_of_adForms hc σ₀ hσ lam Lf Λ c₀ hS hL g hg)
end Formalism.L2.Col
