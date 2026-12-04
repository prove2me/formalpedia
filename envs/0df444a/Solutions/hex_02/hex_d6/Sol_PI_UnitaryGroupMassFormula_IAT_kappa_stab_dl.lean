-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.kappa_stab_dl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:45:35.561813+00:00
-- url     : https://prove2.me/submissions/a806ee81-c04f-47f0-abb5-b298c74a4826

import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Definitions.hex_b9.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayLoc
import Definitions.hex_4d.hex_ba.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PClassE
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_b5.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayCore
import Theorems.hex_d4.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_dual_base_lattice_full
import Theorems.hex_c3.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_level_stabilises_base_lattice
import Theorems.hex_3f.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_one
import Theorems.hex_8c.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_dl_le
import Theorems.hex_49.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_mono
import Theorems.hex_90.hex_ff.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_inv_glob
import Theorems.hex_8e.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_hat_glob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
theorem solution (T : Forms0 D u) (κ : T.cls0.lev.U) :
    κ.1 ∈ stabGL (Formalism.L2.Geo.Def.PC.latA (F := D.host.F)
      (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D 0 (Nat.zero_le _)) T.cls0.lev.Lb)) := by
  have hLb : Formalism.L2.GlobalTheoryTheory.Comp.IsLat T.cls0.lev.Lb := ⟨T.cls0.lev.Lb_fin, T.cls0.lev.Lb_span⟩
  have hΛ := dual_base_lattice_full T.cls0
  have hκ := level_stabilises_base_lattice T κ
  have hU := ((T.cls0.lev.U_eq _).1 κ.2).1
  have hfix : ∀ g : GL (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F),
      g ∈ stabGL (Formalism.L2.Geo.Def.PC.latA (F := D.host.F) T.cls0.lev.Lb) → Formalism.UG.CS.globLat g T.cls0.lev.Lb = T.cls0.lev.Lb := by
    intro g hg
    conv_rhs => rw [← Formalism.L2.GlobalTheoryTheory.Comp.glob_one (F := D.host.F) hLb]
    ext x
    show ((g⁻¹ : GL (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) *ᵥ _ ∈ Formalism.L2.Geo.Def.PC.latA (F := D.host.F) T.cls0.lev.Lb ↔
      ((((1 : GL (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)))⁻¹ : GL (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) *ᵥ _ ∈ Formalism.L2.Geo.Def.PC.latA (F := D.host.F) T.cls0.lev.Lb
    rw [inv_one, Units.val_one, one_mulVec]
    exact ((inv_mem hg) _).symm
  have h1 := Formalism.L2.GlobalTheoryTheory.Comp.glob_dl_le (sigD D) (gramN D 0 (Nat.zero_le _)) T.cls0.lev.Lb κ.1 hU
  have h2 := Formalism.L2.GlobalTheoryTheory.Comp.glob_dl_le (sigD D) (gramN D 0 (Nat.zero_le _)) T.cls0.lev.Lb κ.1⁻¹ (inv_mem hU)
  rw [hfix _ hκ] at h1
  rw [hfix _ (inv_mem hκ)] at h2
  have h3 := Formalism.L2.GlobalTheoryTheory.Comp.glob_mono κ.1 h2
  rw [Formalism.L2.GlobalTheoryTheory.Comp.glob_inv_glob hΛ] at h3
  have heq := le_antisymm h1 h3
  have hst : κ.1⁻¹ ∈ stabGL (Formalism.L2.Geo.Def.PC.latA (F := D.host.F)
      (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D 0 (Nat.zero_le _)) T.cls0.lev.Lb)) := by
    intro y
    have := Formalism.L2.GlobalTheoryTheory.Comp.mem_hat_glob hΛ κ.1 y
    rw [heq] at this
    exact this
  simpa using inv_mem hst
