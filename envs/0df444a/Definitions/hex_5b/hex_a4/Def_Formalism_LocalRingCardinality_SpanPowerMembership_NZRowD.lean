-- Prove2me | Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T09:04:28.887922+00:00
-- url     : https://prove2.me/theorems/5ba426c7-9a85-5288-9d34-c61ce0995c2a
-- title:
--   NZRow D
-- statement:
--   Definitions and structural lemmas for NZRow D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowD.lean

import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_24.hex_8f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_basis_3f775679a4b7
import Theorems.hex_32.hex_bf.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_gen_dd198de4182c
import Theorems.hex_b4.hex_fd.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_lat_9c43534322f5
import Theorems.hex_e1.hex_ce.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_norm_5b7b434168e4
import Theorems.hex_37.hex_5a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdH_good_97378cacea4e
import Theorems.hex_5b.hex_74.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_plNe_3ce41142f5a6
import Theorems.hex_9a.hex_fe.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_wt_nonneg_e00d2eb60a06
import Theorems.hex_2c.hex_be.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_wt_sum_263e880b2fd8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)
def divXStd (n : ℕ → ℕ) (bM : ∀ j, OrthonormalBasis (Fin (n j)) ℂ (D.what₂.Mj j))
    (hg : ∀ j, (D.what₂.MjLat j).gen = genB (bM j)) (kap : ℝ) (hk : 0 < kap) : DivX D where
  geo := geoExample _
  Lev := Empty
  levPr := fun κ => κ.elim
  shv := fun _ κ => κ.elim
  shv_N := fun _ κ => κ.elim
  shv_lev := fun _ κ => κ.elim
  PlP := fun p _ => {w : D.what₂.places.Pl // D.what₂.places.resChar w = p}
  plpFin := fun p _ => PlOver.plFin D p
  plpNe := fun p _ => PlOver.plNe D p
  wtP := fun p _ la => PlOver.wt D p la.1
  divisorWeight_nonneg := fun p _ la => PlOver.wt_nonneg D p la.1
  divisorWeight_sum := fun p _ => PlOver.wt_sum D p
  plP := fun _ _ => Equiv.refl _
  divisorWeight_def := fun _ _ _ => rfl
  jC := fun p _ _ => (teich_Om_equiv p).some.toRingHom.comp (algebraMap (DV.KW p) (TeichOm p))
  Mp := fun _ κ => κ.elim
  md := fun _ κ => κ.elim
  vdd := fun _ _ => 0
  vdd_unram := fun _ _ _ => rfl
  vdd_nonneg := fun _ _ => le_rfl
  CurveM := fun _ κ => κ.elim
  degM := fun _ κ => κ.elim
  htMdl := fun _ κ => κ.elim
  htCurve := fun _ κ => κ.elim
  htCurve_deg := fun _ κ => κ.elim
  MjH := fun j => stdH D.what₂.LL (n j)
  MjH_good := fun j => stdH_good _ _
  jM := fun j => jB D.what₂.embLL (bM j)
  jM_basis := fun j => jB_basis _ _
  jM_lat := fun j _ _ x => by rw [hg]; exact jB_lat _ _ x
  jM_metric := fun j _ _ x => jB_norm _ _ x
  Qp := fun _ => ∅
  degreeZero_partial_set_empty := rfl
  Qp_muAt := fun _ => Finset.notMem_empty _
  Qp_g := fun _ _ _ => Finset.notMem_empty _
  QPl := fun _ => Empty
  qv := fun _ v => v.elim
  qv_gt := fun _ v => v.elim
  qv_char := fun _ _ v => v.elim
  nu := fun _ v => v.elim
  nu_ne := fun _ v => v.elim
  nu_abs := fun _ v => v.elim
  ZQ := fun _ v => v.elim
  quotientLocalValueFirst := fun _ v => v.elim
  typeDim := fun _ v => v.elim
  Comp := fun _ => Empty
  degHH := fun _ c => c.elim
  Yv := fun _ c => c.elim
  Ybd := fun _ c => c.elim
  Lw := fun _ c => c.elim
  iMj := fun _ c => c.elim
  iMj_mem := fun _ c => c.elim
  logLam := fun j σ _ => Real.log (D.what₂.lamP D.what₂.mu0 j σ)
  logLam_base := fun _ _ => rfl
  kapR := fun _ => kap
  kapR_pos := fun _ => hk
  kapR_conj := fun _ => rfl
  MjLat_sub := fun j _ _ => by rw [hg]; exact jB_gen _ _
  phiFr_unram := fun _ κ => κ.elim
  Surf := Empty
  surfCh2 := fun _ => 0
  surfDegOm := fun _ => 0
  SurfFp := Empty
  surfFpCh2 := fun _ => 0
section Kap
variable {D} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
end Kap
end Formalism.BasicNotions.Examples₂.NZ


