-- Prove2me | solution 1 for GlobalTheory.Ker.FockAlg.aPlus_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:55:57.869978+00:00
-- url     : https://prove2.me/submissions/e247c9e7-fe61-4f27-b766-56d31b7fa54a

import Mathlib
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Theorems.hex_d4.hex_50.Thm_GlobalTheory_Ker_FockAlg_th_add
import Theorems.hex_3e.hex_1f.Thm_GlobalTheory_Ker_FockAlg_th_smul
import Theorems.hex_01.hex_d8.Thm_GlobalTheory_Ker_FockAlg_aPlus_eq
import Theorems.hex_09.hex_3a.Thm_GlobalTheory_Ker_FockAlg_eDir_cplx
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b1.hex_a9.Thm_GlobalTheory_Ker_HeisDeriv_dRho_laws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker.FockAlg
section Generic
variable {ι X : Type} {A : ι → (X → ℂ) → (X → ℂ)} {P : (X → ℂ) → Prop}
end Generic
variable {D : D7} {S T : HSp D} (C : Ctx S T)
variable (τ : D.what₂.Tau) (J : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
  (z : Matrix (Fin T.rank) (Fin S.rank) ℂ)
private theorem dRho_smul_add_smul (σ : D.what₂.Tau) (a : Matrix (Fin T.rank) (Fin S.rank) ℂ) {g h : WO S T → ℂ}
    (hg : C.IsTh g) (hh : C.IsTh h) (p q : ℂ) :
    dRho (heisO C.ψ S T) C.θ σ a (p • (g + q • h)) =
      p • dRho (heisO C.ψ S T) C.θ σ a g + (p * q) • dRho (heisO C.ψ S T) C.θ σ a h := by
  have L := HeisDeriv.dRho_laws D S T C
  rw [(L _ (th_add C hg (th_smul C q hh)) σ a).2.2.2.1 p, (L g hg σ a).2.2.1 _ (th_smul C q hh),
    (L h hh σ a).2.2.2.1 q, smul_add, smul_smul]
private theorem aPlus_aPlus_lemma_7 (σ : D.what₂.Tau) (K : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
    (a : Matrix (Fin T.rank) (Fin S.rank) ℂ) (σ' : D.what₂.Tau)
    (K' : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
    (a' : Matrix (Fin T.rank) (Fin S.rank) ℂ) {f : WO S T → ℂ} (hf : C.IsTh f) :
    aPlus (heisO C.ψ S T) C.θ σ K a (aPlus (heisO C.ψ S T) C.θ σ' K' a' f) =
      ((fockScale D σ : ℂ)⁻¹ * (fockScale D σ' : ℂ)⁻¹) •
        (dRho (heisO C.ψ S T) C.θ σ a (dRho (heisO C.ψ S T) C.θ σ' a' f)
          + (-I) • dRho (heisO C.ψ S T) C.θ σ a (dRho (heisO C.ψ S T) C.θ σ' (K' a') f)
          + (-I) • dRho (heisO C.ψ S T) C.θ σ (K a) (dRho (heisO C.ψ S T) C.θ σ' a' f)
          - dRho (heisO C.ψ S T) C.θ σ (K a) (dRho (heisO C.ψ S T) C.θ σ' (K' a') f)) := by
  have L := HeisDeriv.dRho_laws D S T C f hf σ'
  rw [aPlus_eq C σ' K' a', aPlus_eq C σ K a, dRho_smul_add_smul C σ a (L a').1 (L (K' a')).1,
    dRho_smul_add_smul C σ (K a) (L a').1 (L (K' a')).1]
  match_scalars <;> ring_nf <;> (try rw [Complex.I_sq]) <;> ring_nf
end GlobalTheory.Ker.FockAlg
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.FockAlg
variable {D : D7} {S T : HSp D} (C : Ctx S T)
variable (τ : D.what₂.Tau) (J : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
  (z : Matrix (Fin T.rank) (Fin S.rank) ℂ)
namespace GlobalTheory.Ker.FockAlg
theorem _root_.solution {B : C.Bas} (hB : C.IsB B) (τ' : D.what₂.Tau) (z' : Matrix (Fin T.rank) (Fin S.rank) ℂ)
    {f : WO S T → ℂ} (hf : C.IsTh f) :
    aPlus (heisO C.ψ S T) C.θ τ (cplxO 1 (C.sB B τ)) z (aPlus (heisO C.ψ S T) C.θ τ' (cplxO 1 (C.sB B τ')) z' f) =
    aPlus (heisO C.ψ S T) C.θ τ' (cplxO 1 (C.sB B τ')) z' (aPlus (heisO C.ψ S T) C.θ τ (cplxO 1 (C.sB B τ)) z f) := by
  have L := HeisDeriv.dRho_laws D S T C f hf
  obtain ⟨h1, h2⟩ := eDir_cplx C τ z hB τ' z'
  rw [aPlus_aPlus_lemma_7 C τ _ z τ' _ z' hf, aPlus_aPlus_lemma_7 C τ' _ z' τ _ z hf]
  have c1 : _ = ((2 * π * I * (eDir C τ z τ' z' : ℝ) : ℂ)) • f := (L τ z).2.2.2.2.2.2.2 τ' z'
  have c2 : _ = ((2 * π * I * (eDir C τ z τ' (cplxO 1 (C.sB B τ') z') : ℝ) : ℂ)) • f :=
    (L τ z).2.2.2.2.2.2.2 τ' (cplxO 1 (C.sB B τ') z')
  have c3 : _ = ((2 * π * I * (eDir C τ (cplxO 1 (C.sB B τ) z) τ' z' : ℝ) : ℂ)) • f :=
    (L τ (cplxO 1 (C.sB B τ) z)).2.2.2.2.2.2.2 τ' z'
  have c4 : _ = ((2 * π * I * (eDir C τ (cplxO 1 (C.sB B τ) z) τ' (cplxO 1 (C.sB B τ') z') : ℝ) : ℂ)) • f :=
    (L τ (cplxO 1 (C.sB B τ) z)).2.2.2.2.2.2.2 τ' (cplxO 1 (C.sB B τ') z')
  rw [h1] at c4
  rw [h2] at c3
  push_cast at c3
  linear_combination (norm := module)
    ((fockScale D τ : ℂ)⁻¹ * (fockScale D τ' : ℂ)⁻¹) • (c1 - I • c2 - I • c3 - c4)
end GlobalTheory.Ker.FockAlg
