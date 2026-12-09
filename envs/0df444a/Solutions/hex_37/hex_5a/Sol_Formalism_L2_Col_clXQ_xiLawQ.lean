-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_xiLawQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:12.853515+00:00
-- url     : https://prove2.me/submissions/3862ef54-1b84-43a5-94b6-bca67a3c86c3

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hok : L.Ok Ch sel mu cst G m2) {i : ℕ} (al : L.β i) (be : L.β (i + 1))
    (hT : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → TargetEquivarianceAtPrime Ch sel mu cst i w (L.h i al w) (L.h (i + 1) be w))
    (hS : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → SourceEquivarianceAtPrime Ch sel mu cst i w (L.h i al w) (L.h (i + 1) be w)) :
    XiLawQ Ch sel mu cst L i al be := by
  classical
  intro w hw c c' y
  have hwQ : w.1 ∈ QE sel (mu : Chr X.F X.E X.K) := (Finset.mem_union.mp w.2).resolve_left hw

  have hc : c.1.1 ∈ prCat (Pr := Pr) cst.sharp i w.1 (L.h i al w) := by
    exact Subgroup.mem_subgroupOf.1 ((SetLike.ext_iff.1 (hok.grpQ i al ⟨w.1, hwQ⟩) c.1).1 c.2)
  have hc' : c'.1.1 ∈ prCat (Pr := Pr) cst.sharp (i + 1) w.1 (L.h (i + 1) be w) := by
    exact Subgroup.mem_subgroupOf.1 ((SetLike.ext_iff.1 (hok.grpQ (i + 1) be ⟨w.1, hwQ⟩) c'.1).1 c'.2)
  obtain ⟨r, hr, hrx⟩ := hc
  obtain ⟨r', hr', hrx'⟩ := hc'
  have hlam := hok.chrQ i al ⟨w.1, hwQ⟩ c r hr hrx
  have hlam' := hok.chrQ (i + 1) be ⟨w.1, hwQ⟩ c' r' hr' hrx'
  have e1 := hT w hw r' hr' c'.1.1 c'.1.2 hrx' (y ∘ₗ (c.1.1⁻¹).toLinearMap)
  have e2 := hS w hw r hr c.1.1 c.1.2 hrx y
  have hl0 : (((L.levQ i al ⟨w.1, hwQ⟩).lam c : X.Kˣ) : X.K) ≠ 0 := Units.ne_zero _
  unfold XiAt
  rw [Units.val_inv_eq_inv_val]
  change rhoS Ch sel mu i w ((LinearEquiv.det c.1.1⁻¹ : X.Eˣ) : X.E) * rhoT Ch sel mu i w ((LinearEquiv.det c'.1.1⁻¹ : X.Eˣ) : X.E) *
      (_ * E1at Ch sel mu cst i w (L.h i al w) (L.h (i + 1) be w) (c'.1.1.toLinearMap ∘ₗ y ∘ₗ (c.1.1⁻¹).toLinearMap)) =
    (((L.levQ (i + 1) be ⟨w.1, hwQ⟩).lam c' : X.Kˣ) : X.K) * (((L.levQ i al ⟨w.1, hwQ⟩).lam c : X.Kˣ) : X.K)⁻¹ *
      (_ * E1at Ch sel mu cst i w (L.h i al w) (L.h (i + 1) be w) y)
  rw [← e2, hlam', ← hlam]
  have e3 : ∀ a b v E : X.K, a * b * (v * E) = a * v * (b * E) := fun a b v E => by ring
  rw [e3, e1]
  field_simp
end Formalism.L2.Col
