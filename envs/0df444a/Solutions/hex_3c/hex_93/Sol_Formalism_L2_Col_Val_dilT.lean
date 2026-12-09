-- Prove2me | solution 1 for Formalism.L2.Col.Val.dilT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:41:59.98613+00:00
-- url     : https://prove2.me/submissions/e5935465-061e-4691-9cef-51c7f8f6771e

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Theorems.hex_cc.hex_dc.Thm_Formalism_L2_Col_vdil_move
import Theorems.hex_e2.hex_83.Thm_Formalism_L2_Col_vdil_ufGL_ratHom
import Theorems.hex_de.hex_34.Thm_Formalism_L2_Col_vdil_isTr
import Theorems.hex_40.hex_69.Thm_Formalism_L2_Col_vdil_typ_inv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ) (c₀ : DiaG X.E (Pr.vT u)) (hS : DecoPtSurj hc (R.N i) (Pr.vT u) Pr.vGs)
  (eV : {P // P ∈ Pr.vT u} ≃ {v : HeightOneSpectrum (𝓞 X.F) // ((Pr.T u : ℕ) : 𝓞 X.F) ∈ v.asIdeal})
  (heV : ∀ P, IsOver (eV P).1 P.1)
include heV
namespace Formalism.L2.Col
namespace Val
theorem _root_.solution (Q : ValCrd W Λ σ₀ u i) : Val.DilT W Λ hc hX hPr σ₀ hσ u i c₀ hS eV Q := by
  classical
  obtain ⟨⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, rfl⟩ := Q
  intro v a k hk c δ hδ g hg
  obtain ⟨h1, hLv, hD, hf⟩ := hδ
  have hmv := (stepGSD W Λ u i).outSec.mv_smul ((repD (colVal W u i (Pr.vT u) Pr.vGs) (Λ i) c).dia1 v a)
  unfold DecoSet.dia1 at hmv
  obtain ⟨γ, κ, hγ, hκ, e⟩ := vdil_move hc (R.N i) (Pr.vT u) Pr.vGs (basePi_of_ok hX hPr u) (eV v).1 (Λ i).grp hS c₀ v (heV v)
    (rls_T_notUnder hPr u (eV v).1 (eV v).2) k _ (by rw [Pi.mulSingle_eq_same]; exact hk.symm)
    (by intro P' h; exact Pi.mulSingle_eq_of_ne h _) _ _ _ hmv δ h1 hLv.2 hD hf
  funext z
  have h2 := hg γ.1 γ.2 _ _ (κ⁻¹ : levU hc (R.N i) (Pr.vT u) Pr.vGs (Λ i).grp) e z (frMul σ₀ γ.1⁻¹ z) (vdil_isTr σ₀ γ.1 z)
  refine Eq.trans ?_ h2.symm
  have h3 : ((levTyp ((Units.map σ₀.toMonoidHom).comp (Λ i).chr) (κ⁻¹ : levU hc (R.N i) (Pr.vT u) Pr.vGs (Λ i).grp) : ℂˣ) : ℂ) =
      σ₀ (((Λ i).chr (levRed hc (R.N i) (Pr.vT u) Pr.vGs (Λ i).grp κ) : X.Kˣ) : X.K) := by
    rw [vdil_typ_inv]; rfl
  refine Eq.trans ?_ (congrArg (· * _) h3.symm)
  rw [hκ, ← vdil_ufGL_ratHom hc (R.N i) γ, hγ]
  rfl
end Val
end Formalism.L2.Col
