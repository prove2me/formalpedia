-- Prove2me | solution 1 for Formalism.L2.Col.vb_mem_locP_BvLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:52:12.667647+00:00
-- url     : https://prove2.me/submissions/b7ba09e2-e318-452b-b1fc-d3decedd5190

import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
import Theorems.hex_34.hex_32.Thm_Formalism_L2_Col_BvLat_eq_BvLatF
import Theorems.hex_a6.hex_8a.Thm_Formalism_L2_Col_Deco_Ok_LshKer_lattice
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau
import Theorems.hex_f2.hex_1b.Thm_Formalism_L2_Col_mem_localization_iff_forall_localBasis_of_valuation
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_da.hex_1a.Thm_Formalism_L2_Col_round_locP_congr_fam
import Theorems.hex_17.hex_b9.Thm_Formalism_L2_Col_seenC_iff
import Theorems.hex_30.hex_3b.Thm_Formalism_L2_Col_sepElt_of_ok
import Theorems.hex_98.hex_3b.Thm_Formalism_L2_Col_tauOfC_spec
import Theorems.hex_d6.hex_ef.Thm_Formalism_L2_Col_vb_LshKer_le_at
import Theorems.hex_09.hex_9b.Thm_Formalism_L2_Col_vb_sup_lattice
import Theorems.hex_de.hex_1c.Thm_Formalism_L2_Col_vb_sup_le_LshKer
import Theorems.hex_15.hex_b4.Thm_Formalism_L2_Col_vl_resChar_mem
import Theorems.hex_a8.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_isLocBasis
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ)
  (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K))
  (hval : ∀ w (x : X.K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
include hval hPr
open Classical
theorem solution (u : Pr.Word) (j : ℕ) (lam' : X.Tau → DomWeight (R.N j))
    (hn : ∀ τ, (W.lamTrue u j τ).natW = (lam' τ).natW) (w : Pl.Pl) (hw : Pl.resChar w = Pr.T u) (hs : seenC Pr u (pw w))
    (v : {P // P ∈ Pr.vT u}) (d : ColDeco X Pr u (R.N j)) (F : VV X.K (W.lamTrue u j)) :
    haveI := hX.nonempty_Tau
    F ∈ localization₂ (pw w).asIdeal (BvLat W u j v d) ↔
      ∀ B B' : GL (Fin (R.N j)) X.E, IsLocBasis (Pr.T u) (d.1.Lsh : Set (Fin (R.N j) → X.E)) B →
        IsLocBasis (Pr.T u) ((d.1.L ⊔ v.1.asIdeal • d.1.Lsh : Submodule (𝓞 X.E) (Fin (R.N j) → X.E)) : Set (Fin (R.N j) → X.E)) B' →
        ∃ P ∈ vlIntSpan σ₀ Pl w lam', evV X.emb (1 : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) (W.lamTrue u j) σ₀ F =
          fnOf _ (shiftOf (W.lamTrue u j))
            (fun τ => @ite _ (τ = tauOfC (pw w) v.1) (Classical.propDecidable _)
              (atInf (embAt σ₀ X.emb) ((B'⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)
              (atInf (embAt σ₀ X.emb) ((B⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)) P := by
  have := hX.nonempty_Tau
  have ha := sepElt_of_ok hPr u
  have hT : (Pr.T u : 𝓞 X.K) ∈ (pw w).asIdeal := hw ▸ vl_resChar_mem Pl pw hval w
  set τ₀ := tauOfC (pw w) v.1 with hτ₀

  have hsee : pullW τ₀ (pw w) = v.1 := by
    rcases tauOfC_spec hX hPr u (pw w) hT v with h | h
    · exact h
    · exact absurd h ((moveHyp_of_ok hPr u v).st ⟨pullW τ₀ (pw w), (seenC_iff hPr u (pw w)).1 hs τ₀⟩)
  let M : X.Tau → Submodule (𝓞 X.E) (Fin (R.N j) → X.E) := fun τ => if τ = τ₀ then d.1.L ⊔ v.1.asIdeal • d.1.Lsh else d.1.Lsh
  have hM : ∀ τ, Submodule.IsLattice X.E (M τ) := by
    intro τ
    by_cases hτ : τ = τ₀
    · simp only [M, if_pos hτ]; exact vb_sup_lattice d.2 v
    · simp only [M, if_neg hτ]; exact d.2.Lsh_lattice
  have e1 : localization₂ (pw w).asIdeal (BvLat W u j v d) =
      localization₂ (pw w).asIdeal (delK (W.lamTrue u j) fun τ => dualFr (tauLat X.emb τ (M τ))) := by
    rw [BvLat_eq_BvLatF W hX hPr u j hs v d]
    unfold BvLatF
    refine round_locP_congr_fam X.emb (W.lamTrue u j) (pw w) (fun τ => ?_) hM (fun τ => ?_)
    · by_cases hτ : τ = τ₀
      · rw [if_pos hτ]; exact d.2.LshKer_lattice ha v
      · rw [if_neg hτ]; exact d.2.Lsh_lattice
    · by_cases hτ : τ = τ₀
      · have hτ' : τ = tauOfC (pw w) v.1 := hτ
        simp only [M, if_pos hτ]
        rw [if_pos hτ']
        subst hτ
        constructor
        · intro x hx
          obtain ⟨s, hs', hsx⟩ := vb_LshKer_le_at d.2 ha v hx
          refine ⟨s, ?_, hsx⟩
          intro h
          apply hs'
          rw [← hsee]
          exact h
        · intro x hx
          exact ⟨1, by rw [map_one]; exact one_notMem (pw w), by rw [one_smul]; exact vb_sup_le_LshKer d.2 ha v hx⟩
      · have hτ' : ¬ τ = tauOfC (pw w) v.1 := hτ
        simp only [M, if_neg hτ]
        rw [if_neg hτ']
        exact ⟨fun x hx => ⟨1, by rw [map_one]; exact one_notMem (pw w), by rwa [one_smul]⟩,
          fun x hx => ⟨1, by rw [map_one]; exact one_notMem (pw w), by rwa [one_smul]⟩⟩
  rw [e1]
  have key : ∀ B B' : GL (Fin (R.N j)) X.E, IsLocBasis (Pr.T u) (d.1.Lsh : Set (Fin (R.N j) → X.E)) B →
      IsLocBasis (Pr.T u) ((d.1.L ⊔ v.1.asIdeal • d.1.Lsh : Submodule (𝓞 X.E) (Fin (R.N j) → X.E)) : Set (Fin (R.N j) → X.E)) B' →
      (F ∈ localization₂ (pw w).asIdeal (delK (W.lamTrue u j) fun τ => dualFr (tauLat X.emb τ (M τ))) ↔
        ∃ P ∈ vlIntSpan σ₀ Pl w lam', evV X.emb (1 : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) (W.lamTrue u j) σ₀ F =
          fnOf _ (shiftOf (W.lamTrue u j))
            (fun τ => @ite _ (τ = τ₀) (Classical.propDecidable _)
              (atInf (embAt σ₀ X.emb) ((B'⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)
              (atInf (embAt σ₀ X.emb) ((B⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)) P) := by
    intro B B' hB hB'
    have h := mem_localization_iff_forall_localBasis_of_valuation Pl pw hval X.emb σ₀ w (1 : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) (W.lamTrue u j) lam' hn M hM F
      (fun τ => if τ = τ₀ then B' else B) (fun τ => by
        rw [hw]
        by_cases hτ : τ = τ₀
        · simp only [M, if_pos hτ]; exact hB'
        · simp only [M, if_neg hτ]; exact hB)
    have e2 : (fun τ => atInf (embAt σ₀ X.emb) ((((if τ = τ₀ then B' else B) : GL (Fin (R.N j)) X.E)⁻¹ : GL (Fin (R.N j)) X.E) :
        Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) τ) =
        fun τ => @ite _ (τ = τ₀) (Classical.propDecidable _)
          (atInf (embAt σ₀ X.emb) ((B'⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)
          (atInf (embAt σ₀ X.emb) ((B⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ) := by
      funext τ
      by_cases hτ : τ = τ₀
      · rw [if_pos hτ, if_pos hτ]
      · rw [if_neg hτ, if_neg hτ]
    rw [e2] at h
    exact h
  constructor
  · intro h B B' hB hB'
    exact (key B B' hB hB').1 h
  · intro h
    have : Fact (Pr.T u).Prime := ⟨hPr.T_prime u⟩
    obtain ⟨B, hB⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis (Pr.T u) X.E d.1.Lsh d.2.Lsh_lattice.fg d.2.Lsh_lattice.span_eq_top
    obtain ⟨B', hB'⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis (Pr.T u) X.E _ (vb_sup_lattice d.2 v).fg
      (vb_sup_lattice d.2 v).span_eq_top
    exact (key B B' hB hB').2 (h B B' hB hB')
