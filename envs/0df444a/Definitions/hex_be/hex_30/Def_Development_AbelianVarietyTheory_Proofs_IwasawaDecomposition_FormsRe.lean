-- Prove2me | Definitions.hex_be.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsRe
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsRe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:54:25.341604+00:00
-- url     : https://prove2.me/theorems/be30fd79-2635-5a2d-9949-fe33319ad410
-- title:
--   Forms Re
-- statement:
--   Definitions and structural lemmas for Forms Re, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsRe.lean

import Mathlib
import Definitions.hex_99.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RedivisionStructureEq
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.SRe.ColRe
open Formalism.BasicNotions Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.SRe NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : New D)
set_option maxHeartbeats 4000000 in

def formsRe {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} (T : FormsTiedSym D u Ch chOf) :
    FormsTiedSym (reD D Z) u Ch chOf :=
  {
    atT :=
      { eV := T.1.1, piU := T.1.2, piU_K := T.1.3, piU_norm := T.1.4, piU_cong := T.1.5, res := T.1.6,
        res_surj := T.1.7, res_pi := T.1.8, res_conj := T.1.9, res_v := T.1.10, tauOf := T.1.11, seenP := T.1.12 },
    gl := T.2, gl_K := T.3,
    cls := fun i hi a =>
      { lev := (T.4 i hi a).1, y := (T.4 i hi a).2, y_bij := (T.4 i hi a).3, y_lat := (T.4 i hi a).4,
        stabI := (T.4 i hi a).5, stabI_inj := (T.4 i hi a).6, stabI_range := (T.4 i hi a).7 },
    val := fun i hi h =>
      { eY := (T.5 i hi h).1, de := (T.5 i hi h).2, Fi := (T.5 i hi h).3, ipV := (T.5 i hi h).4, rat := (T.5 i hi h).5,
        lat := (T.5 i hi h).6, dil := (T.5 i hi h).7, dilT := (T.5 i hi h).8 },
    glev0 := T.6, lamM := T.7, lamM_eq := T.8, glevM := T.9,
    lv := fun i hi =>
      { pr := (T.10 i hi).1, pr_surj := (T.10 i hi).2, pr_smul := (T.10 i hi).3, pr_ker := (T.10 i hi).4,
        fv_ker := (T.10 i hi).5, prk := (T.10 i hi).6, prk_surj := (T.10 i hi).7, prk_smul := (T.10 i hi).8,
        prk_ker := (T.10 i hi).9, te := (T.10 i hi).10 },
    fMe := T.11, fv := T.12, upN := T.13, dnN := T.14, norm := T.15, bw := T.16,
    ch := fun i h1 h2 β =>
      { lev := (T.17 i h1 h2 β).1, y := (T.17 i h1 h2 β).2, y_bij := (T.17 i h1 h2 β).3, y_lat := (T.17 i h1 h2 β).4,
        stabI := (T.17 i h1 h2 β).5, stabI_inj := (T.17 i h1 h2 β).6, stabI_range := (T.17 i h1 h2 β).7 },
    H := T.18, lamC := T.19, glevC := T.20, eYC := T.21, deC := T.22,
    valC := fun i h1 h2 => { Fi := (T.23 i h1 h2).1, rat := (T.23 i h1 h2).2, lat := (T.23 i h1 h2).3 }, ipVC := T.24,
    normC := T.25, dilC := fun i h1 h2 => { ch := (T.26 i h1 h2).1, dil := (T.26 i h1 h2).2, dilT := (T.26 i h1 h2).3 },
    lvC := fun i x h2 =>
      { pr := (T.27 i x h2).1, pr_surj := (T.27 i x h2).2, pr_smul := (T.27 i x h2).3, pr_ker := (T.27 i x h2).4,
        fv_ker := (T.27 i x h2).5, prk := (T.27 i x h2).6, prk_surj := (T.27 i x h2).7, prk_smul := (T.27 i x h2).8,
        prk_ker := (T.27 i x h2).9, te := (T.27 i x h2).10 },
    fMeC := T.28, fvC := T.29, upC := T.30, dnC := T.31, bwC := T.32, levJ := T.33, lamJ := T.34, lamJ_eq := T.35,
    glevJ := T.36, Yb := T.37, YbFin := T.38, YbAct := T.39, yb := T.40, yb_orbit := T.41, levJ_Lb := T.42,
    levJ_le := T.43, levJ_stab := T.44, levJ_chi := T.45,
    clsP :=
      { lev := T.46.1, y := T.46.2, y_bij := T.46.3, lat := T.46.4, y_lat := T.46.5, lat_fin := T.46.6, stabI := T.46.7,
        stabI_inj := T.46.8, stabI_range := T.46.9 },
    valP := { sg := T.47.1, eW := T.47.2, ptC := T.47.3, ipP := T.47.4, rat := T.47.5, lat := T.47.6 }, normP := T.48,
    lamP := T.49, eigenvalue_eq₂ := T.50, glevP := T.51,
    til :=
      { z0 := T.52.1, lastCoordinateUniformizerVector_spans_orthogonal_line := T.52.2,
        hermitianForm_lastCoordinateUniformizerVector_self := T.52.3, ga := T.52.4, til_lat := T.52.5,
        til_fv := T.52.6 },
    tilLat := T.53, tilFv := T.54, tilAd := { ka := T.55.1, til_ad := T.55.2 }, frExt := T.56, eWz := T.57, evz := T.58,
    jM := T.59, per := T.60, DGam := T.61 }
end GlobalTheory.Mem.SRe.ColRe
end


