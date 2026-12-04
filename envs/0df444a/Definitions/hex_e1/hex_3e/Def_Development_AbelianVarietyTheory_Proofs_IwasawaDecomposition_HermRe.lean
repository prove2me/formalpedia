-- Prove2me | Definitions.hex_e1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermRe
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermRe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:53:01.213873+00:00
-- url     : https://prove2.me/theorems/e13e0fac-8f05-50d3-9c19-f4719ebd1175
-- title:
--   Herm Re
-- statement:
--   Definitions and structural lemmas for Herm Re, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermRe.lean

import Mathlib
import Definitions.hex_99.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RedivisionStructureEq
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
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

def hermRe (H : Formalism.L2.Herm.ColsHermS D) : Formalism.L2.Herm.ColsHermS (reD D Z) :=
  {
    base :=
      { lev0 := H.1.1, Ch := fun a => H.1.2 a, ChFin := H.1.3, Ch_m := fun u => H.1.4 u,
        chOf := fun u i a => H.1.5 u i a,
        lev := fun u i a a_1 a_2 =>
          { Lb := (H.1.6 u i a a_1 a_2).1, Lb_fin := (H.1.6 u i a a_1 a_2).2, Lb_span := (H.1.6 u i a a_1 a_2).3,
            Lb_int := (H.1.6 u i a a_1 a_2).4, Lb_dual := fun y a_3 => (H.1.6 u i a a_1 a_2).5 y a_3,
            Lb_index := (H.1.6 u i a a_1 a_2).6, Uloc := fun v => (H.1.6 u i a a_1 a_2).7 v,
            Uloc_lev := fun v => (H.1.6 u i a a_1 a_2).8 v,
            Uloc_hyp := fun v a_3 a_4 a_5 => (H.1.6 u i a a_1 a_2).9 v a_3 a_4 a_5,
            Uloc_g := fun i_1 v a_3 x a_4 => (H.1.6 u i a a_1 a_2).10 i_1 v a_3 x a_4,
            UlocAlt := fun v a_3 x =>
              { mp := fun a_4 => ((H.1.6 u i a a_1 a_2).11 v a_3 x).1 a_4,
                mpr := fun a_4 => ((H.1.6 u i a a_1 a_2).11 v a_3 x).2 a_4 },
            U := (H.1.6 u i a a_1 a_2).12,
            U_eq := fun x =>
              {
                mp := fun a_3 =>
                  ⟨(((H.1.6 u i a a_1 a_2).13 x).1 a_3).1, fun v => (((H.1.6 u i a a_1 a_2).13 x).1 a_3).2 v⟩,
                mpr := fun a_3 => ((H.1.6 u i a a_1 a_2).13 x).2 a_3 } },
        cls := fun u i h1 hm β =>
          { y := fun a => ⟨((H.1.7 u i h1 hm β).1 a).1, ((H.1.7 u i h1 hm β).1 a).2⟩, y_bij := (H.1.7 u i h1 hm β).2,
            y_lat := fun c x =>
              { mp := fun a => ((H.1.7 u i h1 hm β).3 c x).1 a, mpr := fun a => ((H.1.7 u i h1 hm β).3 c x).2 a },
            stabI := fun c => (H.1.7 u i h1 hm β).4 c, stabI_inj := fun c => (H.1.7 u i h1 hm β).5 c,
            stabI_range := fun c γ =>
              { mp := fun a => ((H.1.7 u i h1 hm β).6 c γ).1 a, mpr := fun a => ((H.1.7 u i h1 hm β).6 c γ).2 a } },
        vT := fun u => H.1.8 u, Fv := fun u v => H.1.9 u v },
    atT := fun u =>
      { piU := (H.2 u).1, piU_K := (H.2 u).2, piU_norm := (H.2 u).3, piU_cong := (H.2 u).4, Pv := fun a => (H.2 u).5 a,
        Pv_max := fun v => (H.2 u).6 v, Pv_pi := fun v => (H.2 u).7 v, Pv_over := fun v => (H.2 u).8 v,
        res := fun v => (H.2 u).9 v, res_surj := fun v => (H.2 u).10 v, res_ker := fun v => (H.2 u).11 v,
        res_F := fun v a => (H.2 u).12 v a,
        seen := fun w a v x y a_1 =>
          { mp := fun a_2 => ((H.2 u).13 w a v x y a_1).1 a_2, mpr := fun a_2 => ((H.2 u).13 w a v x y a_1).2 a_2 },
        disc := fun i a c => (H.2 u).14 i a c, pr := fun i v c => (H.2 u).15 i v c,
        pr_surj := fun i a v c => (H.2 u).16 i a v c, pr_smul := fun i v c a y => (H.2 u).17 i v c a y,
        pr_ker := fun i a v c y =>
          { mp := fun a_1 => ((H.2 u).18 i a v c y).1 a_1, mpr := fun a_1 => ((H.2 u).18 i a v c y).2 a_1 },
        fv_ker := fun i a v c y =>
          { mp := fun a_1 => ((H.2 u).19 i a v c y).1 a_1, mpr := fun a_1 => ((H.2 u).19 i a v c y).2 a_1 },
        prk := fun i v c => (H.2 u).20 i v c, prk_surj := fun i a v c => (H.2 u).21 i a v c,
        prk_smul := fun i v c a y => (H.2 u).22 i v c a y,
        prk_ker := fun i a v c y =>
          { mp := fun a_1 => ((H.2 u).23 i a v c y).1 a_1, mpr := fun a_1 => ((H.2 u).23 i a v c y).2 a_1 },
        te_tie := fun i a v c y a_1 h => (H.2 u).24 i a v c y a_1 h,
        upG := fun i v c a => ⟨((H.2 u).25 i v c a).1, ((H.2 u).25 i v c a).2⟩,
        up_tie := fun i a v c y a_1 =>
          ⟨((H.2 u).26 i a v c y a_1).1,
            ⟨((H.2 u).26 i a v c y a_1).2.1,
              ⟨((H.2 u).26 i a v c y a_1).2.2.1,
                ⟨fun z hz => ((H.2 u).26 i a v c y a_1).2.2.2.1 z hz, fun v' a_2 z hz =>
                  ((H.2 u).26 i a v c y a_1).2.2.2.2 v' a_2 z hz⟩⟩⟩⟩,
        dnG := fun i v c a => ⟨((H.2 u).27 i v c a).1, ((H.2 u).27 i v c a).2⟩,
        dn_tie := fun i a v c g a_1 =>
          ⟨((H.2 u).28 i a v c g a_1).1,
            ⟨((H.2 u).28 i a v c g a_1).2.1,
              ⟨fun z hz => ((H.2 u).28 i a v c g a_1).2.2.1 z hz, fun v' a_2 z hz =>
                ((H.2 u).28 i a v c g a_1).2.2.2 v' a_2 z hz⟩⟩⟩,
        dilG := fun i v a a_1 => ⟨((H.2 u).29 i v a a_1).1, ((H.2 u).29 i v a a_1).2⟩,
        dil_tie := fun i a v a_1 c =>
          ⟨((H.2 u).30 i a v a_1 c).1,
            ⟨fun z hz => ((H.2 u).30 i a v a_1 c).2.1 z hz, fun v' a_2 z hz =>
              ((H.2 u).30 i a v a_1 c).2.2 v' a_2 z hz⟩⟩,
        lattice₂ := fun a => (H.2 u).31 a,
        levP :=
          { Uloc := fun v => (H.2 u).32.1 v, Uloc_lev := fun v => (H.2 u).32.2 v,
            Uloc_hyp := fun v a a_1 => (H.2 u).32.3 v a a_1, Uloc_g := fun i v a x a_1 => (H.2 u).32.4 i v a x a_1,
            U := (H.2 u).32.5,
            U_eq := fun x =>
              { mp := fun a => ⟨(((H.2 u).32.6 x).1 a).1, fun v => (((H.2 u).32.6 x).1 a).2 v⟩,
                mpr := fun a => ((H.2 u).32.6 x).2 a } },
        clsP :=
          { y := fun a => ⟨((H.2 u).33.1 a).1, ((H.2 u).33.1 a).2⟩, y_bij := (H.2 u).33.2,
            y_lat := fun c x => { mp := fun a => ((H.2 u).33.3 c x).1 a, mpr := fun a => ((H.2 u).33.3 c x).2 a },
            stabI := fun c => (H.2 u).33.4 c, stabI_inj := fun c => (H.2 u).33.5 c,
            stabI_range := fun c γ =>
              { mp := fun a => ((H.2 u).33.6 c γ).1 a, mpr := fun a => ((H.2 u).33.6 c γ).2 a } },
        z0 := (H.2 u).34, cocycle_zero_mem_invariants := (H.2 u).35,
        hermitianForm_lastCoordinateUniformizerVector_self := (H.2 u).36,
        tilG := fun a => ⟨((H.2 u).37 a).1, ((H.2 u).37 a).2⟩,
        til_tie := fun c => ⟨((H.2 u).38 c).1, fun v z a a_1 => ((H.2 u).38 c).2 v z a a_1⟩ },
    levelZeroCompatibility := H.3,
    ad :=
      { up0 := fun u v c y a => H.4.1 u v c y a, upI := fun u i h1 hm v c y a => H.4.2 u i h1 hm v c y a,
        dn0 := fun u v c g a => H.4.3 u v c g a, dnI := fun u i h1 hm v c g a => H.4.4 u i h1 hm v c g a,
        dil0 := fun u v a c => H.4.5 u v a c, dilI := fun u i h1 hm v a c => H.4.6 u i h1 hm v a c },
    cof := H.5, piG := H.6, stabMap := H.7, fvI := H.8, std := H.9, baseL := H.10 }
end GlobalTheory.Mem.SRe.ColRe
end


