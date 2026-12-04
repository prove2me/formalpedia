-- Prove2me | solution 1 for GlobalTheory.AdTh.SourceBasis.crea_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:37:19.81498+00:00
-- url     : https://prove2.me/submissions/cc5afda8-b44f-4881-9462-06bded23cfbe

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource
import Theorems.hex_0d.hex_25.Thm_GlobalTheory_AdTh_SourceBasis_dRho_laws
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b1.hex_a9.Thm_GlobalTheory_Ker_HeisDeriv_dRho_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SourceBasis
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
local notation "dR" => Formalism.IndefR.Datum.dRho (heisO ψ S T) θ
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (τ : D.what₂.Tau)
  (J : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
  (z : Matrix (Fin T.rank) (Fin S.rank) ℂ)
include hψ hθ
namespace GlobalTheory.AdTh.SourceBasis
theorem _root_.solution {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (s : Matrix (Fin T.rank) (Fin T.rank) ℂ) {ι : Type} (t : Finset ι) (z : ι → Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    crea (heisO ψ S T) θ τ (cplxO 1 s) (∑ l ∈ t, z l) f = ∑ l ∈ t, crea (heisO ψ S T) θ τ (cplxO 1 s) (z l) f := by
  let F : Matrix (Fin T.rank) (Fin S.rank) ℂ →+ (WO S T → ℂ) :=
    AddMonoidHom.mk' (fun z => crea (heisO ψ S T) θ τ (cplxO 1 s) z f) fun x y => by
      have h := fun x y => (dRho_laws hψ hθ hf τ x).2.2.1 y
      unfold crea cplxO
      rw [Matrix.mul_add, Matrix.add_mul, smul_add, h, h, smul_add]
      abel
  exact map_sum F z t
end GlobalTheory.AdTh.SourceBasis
