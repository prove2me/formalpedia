-- Prove2me | solution 1 for GlobalTheory.KerT.UK.exists_up_of_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:24:41.727099+00:00
-- url     : https://prove2.me/submissions/5d226ff2-5fdb-4c64-9e20-b35e5982a7c1

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_05.hex_02.Thm_GlobalTheory_KerT_UK_intAt_smul_mem
import Theorems.hex_d2.hex_54.Thm_GlobalTheory_KerT_UK_f_sub
import Theorems.hex_c1.hex_07.Thm_GlobalTheory_KerT_UK_hom_smul
import Theorems.hex_98.hex_4d.Thm_GlobalTheory_KerT_UK_up_ok
import Theorems.hex_0f.hex_45.Thm_GlobalTheory_KerT_UK_up_at
import Theorems.hex_9e.hex_e2.Thm_GlobalTheory_KerT_UK_up_at_ne
import Theorems.hex_de.hex_86.Thm_GlobalTheory_KerT_UK_up_f_ne
import Theorems.hex_55.hex_2c.Thm_GlobalTheory_KerT_UK_up_f
import Theorems.hex_d6.hex_5e.Thm_GlobalTheory_KerT_UK_up_smul_mem
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_KerT_UK_inv_mem_up
import Theorems.hex_3c.hex_27.Thm_GlobalTheory_KerT_UK_intAt_inv_mul
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_4f.Thm_Formalism_L2_Col_Deco_Ok_up_f_inv
import Theorems.hex_d4.hex_17.Thm_Formalism_L2_Col_Deco_up_f
import Theorems.hex_a3.hex_e5.Thm_Formalism_L2_Col_Deco_up_f_ne
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
variable {P : ST} (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG' P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
  {d : Deco E a ST SG} {d' : Deco E b ST SG'} (hd : d.Ok) (hd' : d'.Ok) {x : HomE E a b}
include hP hP' hq hq2 hd'
namespace GlobalTheory.KerT.UK
theorem _root_.solution {d₀ : Deco E a ST SG} (hd₀ : d₀.Ok) (h₀ : d₀.IsUp P q d) (r₀ : Rel d₀ d' x) :
    ∃ d₁ : Deco E b ST SG', d₁.Ok ∧ d'.IsUp P q d₁ ∧ Rel d d₁ x := by
  have hd := up_ok hP hq hq2 hd₀ h₀
  have h₀' := h₀
  obtain ⟨x₀, hx₀, hf₀, hd0⟩ := h₀'
  obtain ⟨m1, m2⟩ := r₀ P x₀ (le_locP _ _ hx₀)
  obtain ⟨s, hs, m3⟩ := (mem_locP _ _ _).1 m1
  obtain ⟨t, p, hp, etp⟩ := P.1.isMaximal.exists_inv hs
  have e1 : x x₀ = t • s • x x₀ + p • x x₀ := by rw [← mul_smul, ← add_smul, etp, one_smul]
  have hw : t • s • x x₀ ∈ d'.N := Submodule.smul_mem _ t m3
  have hfw : d'.f P (t • s • x x₀) = 1 := by
    have := hd'.f_add P _ (le_locP _ _ hw) _ (Submodule.smul_mem _ p m1)
    rw [← e1, hd'.f_smul P p _ m1, Ideal.Quotient.eq_zero_iff_mem.2 hp, zero_mul, add_zero, m2, hf₀] at this
    exact this.symm
  have h₁ : d'.IsUp P q (d'.up P q (t • s • x x₀)) := ⟨_, hw, hfw, rfl⟩
  have hle : ∀ v ∈ d'.at P.1, v ∈ (d'.up P q (t • s • x x₀)).at P.1 := fun v hv => ((up_at hP' hq hq2 hd' h₁ v).1 hv).1
  refine ⟨_, up_ok hP' hq hq2 hd' h₁, h₁, fun Q y hy => ?_⟩
  by_cases hQ : Q = P
  · subst hQ
    have he : (algebraMap (𝓞 E) E q)⁻¹ • x₀ ∈ d.at Q.1 := hd0 ▸ inv_mem_up hP hq hq2 hd₀ hx₀ hf₀
    have hfe : d.f Q ((algebraMap (𝓞 E) E q)⁻¹ • x₀) = 1 := hd0 ▸ hd₀.up_f_inv Q hP hq hq2 hx₀ hf₀
    have hxe : x ((algebraMap (𝓞 E) E q)⁻¹ • x₀) ∈ (d'.up Q q (t • s • x x₀)).at Q.1 := by
      have e2 : x ((algebraMap (𝓞 E) E q)⁻¹ • x₀) = (algebraMap (𝓞 E) E q)⁻¹ • (t • s • x x₀) +
          ((algebraMap (𝓞 E) E q)⁻¹ * algebraMap (𝓞 E) E p) • x x₀ := by
        rw [mul_smul, algebraMap_smul, ← smul_add, ← e1, map_smul]
      rw [e2]
      exact add_mem (inv_mem_up hP' hq hq2 hd' hw hfw) (hle _ (intAt_smul_mem (intAt_inv_mul hq hq2 hp) m1))
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (d.f Q y)
    have hl : y - c • (algebraMap (𝓞 E) E q)⁻¹ • x₀ ∈ d₀.at Q.1 := by
      rw [up_at hP hq hq2 hd₀ h₀, f_sub hd Q hy (Submodule.smul_mem _ c he), hd.f_smul Q c _ he, hfe, mul_one, hc, sub_self]
      exact ⟨sub_mem hy (Submodule.smul_mem _ c he), rfl⟩
    have hxy : x y ∈ (d'.up Q q (t • s • x x₀)).at Q.1 := by
      have := add_mem (hle _ (r₀ Q _ hl).1) (Submodule.smul_mem _ c hxe)
      rwa [← hom_smul x c, ← map_add, sub_add_cancel] at this
    refine ⟨hxy, ?_⟩
    rw [up_f h₁ hxy, ← hom_smul, (r₀ Q _ (up_smul_mem hP hq hq2 hd₀ h₀ hy)).2, up_f h₀ hy]
  · rw [← up_at_ne hP hq hq2 hd₀ h₀ hQ] at hy
    rw [← up_at_ne hP' hq hq2 hd' h₁ hQ, ← up_f_ne h₁ hQ, ← up_f_ne h₀ hQ]
    exact r₀ Q y hy
end GlobalTheory.KerT.UK
