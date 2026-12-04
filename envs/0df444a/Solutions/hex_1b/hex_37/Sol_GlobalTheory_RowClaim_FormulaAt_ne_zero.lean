-- Prove2me | solution 1 for GlobalTheory.RowClaim.FormulaAt.ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:59:38.904485+00:00
-- url     : https://prove2.me/submissions/0980a415-3bc9-45cb-899e-db9edb667f40

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull
open GlobalTheory GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
namespace GlobalTheory.RowClaim
namespace FormulaAt
theorem _root_.solution {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {ch : Choice R} {κ : ℂ} {ze : T → D.what₂.LL}
    (h : FormulaAt ch κ ze) {t : T} (hc : cTot ch t ≠ 0) {x : A.fam.amb.FR t}
    (hx : x ∈ (A.fam.R t).goodF A.fam.X) {a : Fin ch.n} (h0 : psiK ch a (R.Th t (R.jX t x)) ≠ 0) : κ ≠ 0 := by
  intro hκ
  obtain ⟨n, hn, hpow⟩ := h.1 t

  have hz : D.what₂.embLL (ze t) ≠ 0 := by
    intro hz0
    have e1 := congrArg D.what₂.embLL hpow
    rw [map_pow, map_one, hz0, zero_pow hn.ne'] at e1
    exact zero_ne_one e1

  have e := h.2 t x hx a
  rw [hκ, zero_mul] at e
  exact mul_ne_zero (mul_ne_zero hz hc) h0 e
end FormulaAt
end GlobalTheory.RowClaim
