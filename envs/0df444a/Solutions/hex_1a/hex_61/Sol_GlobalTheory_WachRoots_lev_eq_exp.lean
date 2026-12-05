-- Prove2me | solution 1 for GlobalTheory.WachRoots.lev_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:36.407109+00:00
-- url     : https://prove2.me/submissions/f2fab66b-c1cf-4dde-af0c-731c3d159dfb

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_30.hex_b3.Thm_GlobalTheory_WachExp_ev_unique
import Theorems.hex_9e.hex_60.Thm_GlobalTheory_WachExp_norm_root_sub_one_lt
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_WachRoots_eq_exp
import Theorems.hex_dc.hex_87.Thm_GlobalTheory_WachRoots_exists_levOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open GlobalTheory.AdmLoc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K LL : FinExt l} {f : ℕ}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) f)
theorem solution (i : ZMod f) (ζ : ↥(OL LL)) (hζ : IsPrimitiveRoot (ζ : ↥LL.1) l) (jj : (↥(OL LL))⟦X⟧ →+* (↥LL.1)⟦X⟧)
    (hj : IsExpAt (OL LL).val.toRingHom ζ jj) (a : LetA ↥(OL LL) f) : W.lev i (ζ : ↥LL.1) a = jj (a i) := by
  haveI : CharZero ↥LL.1 := algebraRat.charZero _
  obtain ⟨E, h0, h1, hE⟩ := W.lev_π i (ζ : ↥LL.1) ⟨1, by rwa [P.PD_p, pow_one]⟩
  rw [eq_exp E h0 h1] at hE
  obtain ⟨ψ, g1, g2, g3⟩ := exists_levOne W i (ζ : ↥LL.1)
  have h := GlobalTheory.WachExp.ev_unique LL (C (ζ : ↥LL.1) * exp ↥LL.1 - 1)
    (by simpa using GlobalTheory.WachExp.norm_root_sub_one_lt LL hζ.pow_eq_one) ψ jj
    g1 hj.1 (g2.trans (eq_sub_of_add_eq' hE)) hj.2
  rw [g3, h]
