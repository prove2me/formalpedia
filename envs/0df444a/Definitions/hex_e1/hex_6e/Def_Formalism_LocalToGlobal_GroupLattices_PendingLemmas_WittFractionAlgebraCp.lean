-- Prove2me | Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:15:56.373628+00:00
-- url     : https://prove2.me/theorems/e16e3493-82cb-52fa-9c43-638af3bb9206
-- title:
--   Witt Fraction Algebra Cp
-- statement:
--   Definitions and structural lemmas for Witt Fraction Algebra Cp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittFractionAlgebraCp.lean

import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
import Definitions.hex_84.hex_97.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_XiOfSpec
import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ee.hex_7b.Thm_Formalism_L2_G_Oc_K
import Theorems.hex_87.hex_e9.Thm_Formalism_L2_G_Oc_rank1
import Theorems.hex_3e.hex_2c.Thm_Formalism_L2_G_Oc_val
import Theorems.hex_b6.hex_0d.Thm_Formalism_L2_G_Pend_CEmb_mem_iff
import Theorems.hex_af.hex_e0.Thm_Formalism_L2_G_Pend_OcC_rank1
import Theorems.hex_f5.hex_8c.Thm_Formalism_L2_G_Pend_OcC_val
import Theorems.hex_91.hex_3f.Thm_Formalism_L2_G_Pend_aw_tgt
import Theorems.hex_a9.hex_ce.Thm_Formalism_L2_G_Pend_del_deg
import Theorems.hex_7f.hex_18.Thm_Formalism_L2_G_Pend_len_edge
import Theorems.hex_f6.hex_e4.Thm_Formalism_L2_G_Pend_len_other
import Theorems.hex_d4.hex_06.Thm_Formalism_L2_G_Pend_norm_wToC_le
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat
import Theorems.hex_1e.hex_6b.Thm_Formalism_L2_G_Pend_stab_fin
import Theorems.hex_2f.hex_1c.Thm_Formalism_L2_G_Pend_thF_frm
import Theorems.hex_fa.hex_fb.Thm_Formalism_L2_G_Pend_weight_update_at_place
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap
import Theorems.hex_de.hex_14.Thm_Formalism_L2_G_witt_mem_integers_Cp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
@[reducible] def wittFractionAlgebraCp (p : ℕ) [Fact p.Prime] : Algebra (K0 p) ℂ_[p] := (k0ToC p).toAlgebra
@[reducible] def algKfC {G : GAtP p} (E : CEmb G) : Algebra G.Kf ℂ_[p] := E.iK.toAlgebra
abbrev DelTy (X : Sys p) (E : CEmb X.G) : Type :=
  letI := algKfC E
  ∀ j, (X.Pj j).Xsp →ₗ[X.G.Kf] MvPowerSeries (X.ZA j) ℂ_[p] →ₗ[X.G.Kf] XspC (X.Pj (j + 1)) ℂ_[p]
def DelDeg (X : Sys p) (E : CEmb X.G) (DelF : DelTy X E) : Prop :=
  letI := algKfC E
  ∀ j (G : (X.Pj j).Xsp) (f : MvPowerSeries (X.ZA j) ℂ_[p]),
    (∀ n : X.ZA j →₀ ℕ, (∀ (v : X.Pl) (s : Fin (X.G.P.n' v)),
        ((∑ a, ∑ b, n ⟨v, (s, a, b)⟩ : ℕ) : ℤ) = ∑ i ∈ Finset.Icc 1 (NN X.G.P.m X.t (j + 1)), X.nuv v (j + 1) s i) →
      MvPowerSeries.coeff n f = 0) → DelF j G f = 0
abbrev pendOf (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    (be : MvPowerSeries (Fin 2) (K0 p))
    (ThF : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])
    (DelF : DelTy X E) (hDel : DelDeg X E DelF) : Pend X :=
  letI := wittFractionAlgebraCp p
  letI := algKfC E
  { Kc := ℂ_[p]
    Oc := OcC p
    Oc_val := OcC_val
    witt_mem_integers_Cp := fun x => by
      show ‖k0ToC p (algebraMap (WW p) (K0 p) x)‖ ≤ 1
      rw [witt_fraction_to_Cp_algebraMap]
      exact norm_wToC_le p x
    Oc_K := fun x => E.mem_iff x
    Oc_rank1 := OcC_rank1
    be := be
    Rep := repOf X.Lv hfin
    Rep_lat := repOf_lat X.Lv hfin
    Rep_ex := fun j _ => repOf_ex X.Lv hfin j
    stab_fin := fun j _ => stab_fin X hst j
    Frm := Frm X
    ThA := fun j La La' φ => thA ℂ_[p] φ (ThF j La La')
    bc := fun _ _ _ φ => bc ℂ_[p] φ
    ThF := ThF
    ThF_frm := fun j La La' φ => thF_frm ℂ_[p] φ (ThF j La La')
    DelF := DelF
    Del_deg := hDel
    len := len X
    len_edge := len_edge X
    len_other := len_other X
    Aw := Aw X
    aw := aw X
    weight_update_at_place := weight_update_at_place X
    aw_tgt := aw_tgt X
    Xi := xiOf X ℂ_[p] ThF }
abbrev pendC (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    (be : MvPowerSeries (Fin 2) (K0 p))
    (ThF : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p]) : Pend X :=
  letI := algKfC E
  pendOf X E hfin hst be ThF (delF X ℂ_[p]) (del_deg X ℂ_[p])
end Formalism.L2.G.Pend


