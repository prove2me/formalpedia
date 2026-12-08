-- Prove2me | solution 1 for GlobalTheory.GeoLevel.actW_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:08:21.048712+00:00
-- url     : https://prove2.me/submissions/ef672837-2024-436f-9b6e-5706c2ee4488

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFramedPointOfLevelMove
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevActMemMlat
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevMemCuspA
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.L2.Pj Formalism.IndefR.FWT
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
namespace GlobalTheory.GeoLevel
theorem _root_.solution {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (g : G)
    (hk : ∃ k, Lev.IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) k) (σ : D.what₂.LL →+* ℂ) (X : MMap (R.MW i σ))
    (v : (R.MW i σ).Vec) (h : GA D (Wc D i)) : actW R i σ g X v h = X v (h * hk.choose) := by
  have h1 : Lev.levChi (Wc D i) (R.βW i) (Lev.flagL (R.datWp i R.triv)) hk.choose = 1 := by
    have : levFn (R.βW i) (Lev.flagL (R.datWp i R.triv)) (Lev.finE (Wc D i) hk.choose) = 1 := by
      unfold levFn
      rw [Finset.prod_eq_one, Finset.prod_eq_one, mul_one, mul_one]
      · unfold ext1
        split_ifs <;> rfl
      · intro PP hPP
        exact absurd hPP (Finset.notMem_empty _)
      · intro PP _
        exact Finset.prod_eq_one fun c hc => absurd (Finset.mem_range.1 hc) (Nat.not_lt_zero _)
    rw [Lev.levChi, this, Units.val_one]
  show Lev.actG0 (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) (X v) h = _
  have h2 : Lev.actG0 (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) (X v) = fun h =>
      (Lev.levChi (Wc D i) (R.βW i) (Lev.flagL (R.datWp i R.triv)) hk.choose)⁻¹ * X v (h * hk.choose) := dif_pos hk
  rw [h2, h1, inv_one]
  exact one_mul _
end GlobalTheory.GeoLevel
