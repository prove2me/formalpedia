-- Prove2me | solution 1 for GlobalTheory.VacSign.sgnW_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:43.357731+00:00
-- url     : https://prove2.me/submissions/1957db4b-e596-48b2-b8a7-d547998dbbe9

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_90.hex_cc.Thm_GlobalTheory_SplitScalar_symplOH_add_right
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_0f.hex_25.Thm_GlobalTheory_SplitScalar_symplOH_skew
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_9b.hex_b9.Thm_GlobalTheory_VacSign_symplOH_self
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LatVac
variable {D : D7}
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
private theorem portHelpere8375a98034e {ψ : AddChar (AF D.host.F) ℂ} {u u' : WO S T} (h : ψ (symplO S T u u') = 1) :
    ψ (symplOH S T u u') * ψ (symplOH S T u u') = 1 := by
  rw [← ψ.map_add_eq_mul, symplOH, ← add_mul, ← RingHom.map_add, add_halves, RingHom.map_one, one_mul, h]
end GlobalTheory.LatVac
end
end


section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacSign
open GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
private theorem portHelper25dc860ef54a (a : AE D) (x y : WO S T) : symplOH S T (a • x) y = symplOH S T x (cA D a • y) := by
  rw [symplOH, symplOH, SplitScalar.symplO_smul]
end GlobalTheory.VacSign
end
end


section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacSign
open GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
private theorem portHelper28de2432eaed {w : AE D} (hw : w + cA D w = 1) (u u' : WO S T) :
    symplOH S T u u' + symplOH S T (u + u') (w • (u + u')) =
      symplOH S T u (w • u) + symplOH S T u' (w • u') + symplO S T u (w • u') := by
  have h1 : symplOH S T u u' = symplOH S T u (w • u') + symplOH S T u (cA D w • u') := by
    rw [← SplitScalar.symplOH_add_right, ← add_smul, hw, one_smul]
  have h2 : symplOH S T u' (w • u) = -symplOH S T u (cA D w • u') := by
    rw [SplitScalar.symplOH_skew, GlobalTheory.VacSign.portHelper25dc860ef54a]
  rw [smul_add, SplitScalar.symplOH_add_left, SplitScalar.symplOH_add_right, SplitScalar.symplOH_add_right, h1, h2,
    ← SplitScalar.symplOH_add_self]
  ring
end GlobalTheory.VacSign
end
end


section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacSign
open GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
private theorem portHelper9d287e50e78d (ψ : AddChar (AF D.host.F) ℂ) {w : AE D} (hw : w + cA D w = 1) {u u' : WO S T}
    (h : ψ (symplO S T u (w • u')) = 1) :
    ψ (symplOH S T u u') * sgnW ψ w (u + u') = sgnW ψ w u * sgnW ψ w u' := by
  rw [sgnW, ← ψ.map_add_eq_mul, GlobalTheory.VacSign.portHelper28de2432eaed hw, ψ.map_add_eq_mul, ψ.map_add_eq_mul, h, mul_one, sgnW, sgnW]
end GlobalTheory.VacSign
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
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacSign
open GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}

theorem solution (ψ : AddChar (AF D.host.F) ℂ) {w : AE D} (hw : w + cA D w = 1) {u : WO S T}
    (h : ψ (symplO S T u (w • u)) = 1) : sgnW ψ w (2 • u) = 1 := by
  have h1 := GlobalTheory.VacSign.portHelper9d287e50e78d ψ hw h
  rw [symplOH_self, ψ.map_zero_eq_one, one_mul] at h1
  rw [two_nsmul, h1]
  exact GlobalTheory.LatVac.portHelpere8375a98034e h
