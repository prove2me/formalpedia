-- Prove2me | solution 1 for GlobalTheory.TilClass.exists_ext_frame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:25:26.94942+00:00
-- url     : https://prove2.me/submissions/a7c0c3a3-996b-41d3-88f0-822944e5a66f

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Theorems.hex_39.hex_94.Thm_Formalism_L2_Col_DecoSet_til_val
import Theorems.hex_31.hex_62.Thm_GlobalTheory_FrameDeco_exists_deco_of_frames
import Theorems.hex_85.hex_02.Thm_GlobalTheory_Mem_Col2_tilFr_deco
import Theorems.hex_0e.hex_6d.Thm_GlobalTheory_Mem_Col2_tilFr_injective
import Theorems.hex_94.hex_68.Thm_GlobalTheory_Mem_Col2_tilFr_smul
import Theorems.hex_23.hex_85.Thm_GlobalTheory_TilClass_exists_ext_deco
import Theorems.hex_f2.hex_f2.Thm_GlobalTheory_TilClass_glint_of_sumE
import Theorems.hex_b2.hex_8e.Thm_GlobalTheory_TilClass_sumE_pass
import Theorems.hex_f0.hex_7f.Thm_GlobalTheory_TopStep_extUH_val
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_TopStep_isLiftFr_tilH
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal) (hQ : ∀ P : Q, pi ∉ P.1.asIdeal)
include hT
end Til
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E]
end Til
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal) (hQ : ∀ P : Q, pi ∉ P.1.asIdeal)
include hT hG hQ
end Til
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal) (hQ : ∀ P : Q, pi ∉ P.1.asIdeal)
include hT hG hQ
end Til
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal) (hQ : ∀ P : Q, pi ∉ P.1.asIdeal)
include hT hG hQ
end Til
end GlobalTheory.Mem.Col2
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
noncomputable section
open GlobalTheory GlobalTheory.TilClass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.TopStep (sumE prH extI redGL)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable (hconj : ∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a))
  (hbig : 2 ^ Module.finrank ℚ E < ∏ P ∈ ST, Ideal.absNorm P.asIdeal) {pi : 𝓞 E}
  (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
include hconj hbig hT hG
theorem solution (hQ : ∀ P : Q, pi ∉ P.1.asIdeal) (a : UF E N × GLG E N SG × GLQ E N Q) (p q : DecoF E n ∅ SG Q)
    (H : a • tilFr (ST := ST) hN pi p = tilFr (ST := ST) hN pi q) :
    ∃ g : UF E n × GLG E n SG × GLQ E n Q, a = (extUH hN g.1, extGH hN g.2.1, extQ E hN Q g.2.2) ∧ g • p = q := by
  obtain ⟨γ, k, c⟩ := a
  have H1 : (γ, k) • (tilFr (ST := ST) hN pi p).deco = (tilFr (ST := ST) hN pi q).deco := congrArg DecoF.deco H
  rw [tilFr_deco hN hT hG hQ, tilFr_deco hN hT hG hQ] at H1
  obtain ⟨γ', h, rfl, rfl, -⟩ := exists_ext_deco hN hconj hbig hT hG _ _ γ k H1
  have e : ∀ P, (c P).1 = sumE hN ((q.fr P)⁻¹ * γ'.1 * p.fr P) 1 := fun P => by
    have h1 : (extUH hN γ').1 * (tilFr (ST := ST) hN pi p).fr P * ((c P).1)⁻¹ = (tilFr (ST := ST) hN pi q).fr P :=
      congrArg (fun x => DecoF.fr x P) H
    rw [tilFr_fr hN hT hG hQ, tilFr_fr hN hT hG hQ, TopStep.extUH_val, mul_inv_eq_iff_eq_mul] at h1
    rw [← sumE_pass hN _ _ _ (unitOf pi), mul_assoc, h1, inv_mul_cancel_left]
  have hi : ∀ P : Q, (q.fr P)⁻¹ * γ'.1 * p.fr P ∈ GLint E n P.1 := fun P => glint_of_sumE hN (e P ▸ (c P).2)
  obtain rfl : c = extQ E hN Q fun P => ⟨_, hi P⟩ := funext fun P => Subtype.ext (e P)
  refine ⟨(γ', h, _), rfl, tilFr_injective (ST := ST) hN hT hG hQ ?_⟩
  rw [tilFr_smul hN hT hG hQ]
  exact H
