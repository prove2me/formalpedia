-- Prove2me | solution 2 for GlobalTheory.Ker.latVac_th_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:40:15.293631+00:00
-- url     : https://prove2.me/submissions/37b46ae9-d7b3-47ef-8a4b-0ba85d3da114

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_2a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestFunctionOfFockVacuumThetaFunctionStatement
import Definitions.hex_42.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixedStatement
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeVacuaTensorCorrespondLine
import Theorems.hex_bc.hex_a8.Thm_GlobalTheory_Ker_epsW_neg_rows
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_0e.hex_df.Thm_GlobalTheory_T_adelicZakTheta_exists_unique
import Theorems.hex_d8.hex_c1.Thm_GlobalTheory_T_isLatticeVacuum_iff_signedRational_fixed
import Theorems.hex_20.hex_53.Thm_GlobalTheory_T_thetaKernel_testFunction_map_linear_injective_equivariant
import Theorems.hex_5a.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimA_sympl
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker
namespace GlobalTheory.Ker
theorem _root_.solution (D : D7) (S T : HSp D) (C : Ctx S T) (w : D.host.E) (hw : IsIntegral ℤ w)
    (h1 : w + cc w = 1) (h2 : IdemTwo w) (M : ℕ) (Λ : Lt D.host.E S.rank) (hΛ : Λ ∈ Vset D.host.E S.rank M)
    (L : Lt D.host.E T.rank) (hL : SelfD C.X L) (x : Frame C.X.Ψ T.rank) (hx : x ∈ C.X.dom)
    (φ : TF S.rank C.g) (hφ : SW.IsSB φ) :
    IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) (C.Th x φ) ↔
      ∀ y ∈ tens Λ L, SW.epsW C.X w y • heisG C.X C.bas y φ = φ := by
  have hth : C.IsTh (C.Th x φ) := (GlobalTheory.T.adelicZakTheta_exists_unique D S T C x hx φ hφ).1.1
  rw [GlobalTheory.T.isLatticeVacuum_iff_signedRational_fixed D S T C w hw h1 h2 M Λ hΛ L hL _ hth]
  have hsb : ∀ y, SW.IsSB (heisG C.X C.bas y φ) := fun y =>
    ((GlobalTheory.SW.heisG_laws D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even).2.2.2 y φ hφ).1
  have hrho := (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx φ hφ).2.2.1
  constructor
  · intro h y hy
    have h' := h (-y) (neg_mem hy)
    rw [hrho, neg_neg, epsW_neg_rows] at h'
    have hsb' : SW.IsSB (SW.epsW C.X w y • heisG C.X C.bas y φ) :=
      GlobalTheory.SW.TensVac.rho_sb (idx := C.idx) (hs := C.sympl) (hn := C.even) y hφ
    rw [← (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ (hsb y)).2.1] at h'
    exact ((GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ hsb').1 φ hφ).2 h'
  · intro h y hy
    have h' := h (-y) (neg_mem hy)
    rw [epsW_neg_rows] at h'
    rw [hrho, ← (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ (hsb (-y))).2.1, h']
end GlobalTheory.Ker
