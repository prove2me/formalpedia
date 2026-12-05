-- Prove2me | solution 1 for GlobalTheory.LocEltLocal.locAt_of_isLocElt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:26:43.580587+00:00
-- url     : https://prove2.me/submissions/e50c6b2c-93a2-4d36-8996-27ec397751ba

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Definitions.hex_8f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocAtOfIsLocElt
import Theorems.hex_b0.hex_99.Thm_GlobalTheory_HeckeRowsCompare_locAt_iff
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_HeckeRowsCompare_mem_locGrp
import Theorems.hex_ac.hex_00.Thm_GlobalTheory_HeckeRowsCompare_suppF_iff
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions IsDedekindDomain NumberField
noncomputable section
open GlobalTheory GlobalTheory.LocEltLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {D : Formalism.BasicNotions.D7} (V : Formalism.BasicNotions.TH.HSp D) (P : Formalism.L2.DIV.Pl D.host.E)
    (x : Formalism.IndefR.Bridge.Gf V) (_hP : GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.IsInertPl P) (h : Formalism.IndefR.Links.IsLocElt V P x) :
    GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.LocAt V (GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.plF P) x := by
  obtain ⟨e, f, g, hpi, hg, hx, hs⟩ := h
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.IdemSupport.exists_comp D
  obtain ⟨-, ε, hε, rfl⟩ := GlobalTheory.IdemSupport.of_isPrimeIdem hΦ hpi
  have h1 := (GlobalTheory.HeckeRowsCompare.suppF_iff V hε hg).1 hs
  rw [GlobalTheory.HeckeRowsCompare.mem_locGrp] at h1
  have h2 : GlobalTheory.HeckeRowsCompare.fin V g = x := Subtype.ext hx.symm
  rw [h2] at h1
  exact (GlobalTheory.HeckeRowsCompare.locAt_iff V _ x).2 h1
