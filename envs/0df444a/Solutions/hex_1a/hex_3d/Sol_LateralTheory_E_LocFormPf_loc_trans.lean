-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.loc_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:47.35956+00:00
-- url     : https://prove2.me/submissions/d3a1bce9-45c5-473f-9f89-0497f29a0310

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop}
    (hP : ∀ (V W : Scheme.{0}) (k : W ⟶ V) (g : V ⟶ U), P V g → P W (k ≫ g))
    (h : Loc U fun V g => Loc V fun W k => P W (k ≫ g)) : Loc U P := by
  obtain ⟨S, hS, hS'⟩ := h
  let R : Sieve U := { arrows := fun V g => P V g, downward_closed := fun {V W g} hg k => hP V W k g hg }
  refine ⟨R, Scheme.etaleTopology.transitive hS R fun V g hg => ?_, fun V g hg => hg⟩
  obtain ⟨T, hT, hT'⟩ := hS' V g hg
  exact Scheme.etaleTopology.superset_covering (fun W k hk => hT' W k hk) hT
end LateralTheory.E.LocFormPf
