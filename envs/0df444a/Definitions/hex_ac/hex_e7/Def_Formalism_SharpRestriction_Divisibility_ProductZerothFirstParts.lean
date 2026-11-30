-- Prove2me | Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
-- name    : Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:38:34.99405+00:00
-- url     : https://prove2.me/theorems/ace7b558-9f15-419b-8d04-417ccee3cd75
-- title:
--   Product Zeroth First Parts
-- statement:
--   Definitions and structural lemmas for Product Zeroth First Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ProductZerothFirstParts.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions
def rootsPrimeTo (l : ℕ) [Fact l.Prime] : Set ℂ_[l] :=
  {ζ | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n l ∧ ζ ^ n = 1}
def Wfrac (l : ℕ) [Fact l.Prime] : Subalgebra ℚ_[l] ℂ_[l] :=
  (Algebra.adjoin ℚ_[l] (rootsPrimeTo l)).topologicalClosure
def Wint (l : ℕ) [Fact l.Prime] : Set ℂ_[l] := {x | x ∈ Wfrac l ∧ ‖x‖ ≤ 1}
def rho (l : ℕ) : ℝ := 1 / ((l : ℝ) ^ 2 - 1)
def gam (l : ℕ) : ℝ := (l : ℝ) / ((l : ℝ) ^ 2 - 1)
def expS (K : Type*) [Field K] [CharZero K] {τ : Type*} (f : MvPowerSeries τ K) : MvPowerSeries τ K :=
  PowerSeries.subst f (PowerSeries.exp K)
section Be
variable (l d : ℕ) [Fact l.Prime] [NeZero d]
def bideg (m : ZMod d →₀ ℕ) : ℕ × ℕ :=
  (m.sum fun s n => if Even s.val then n else 0, m.sum fun s n => if Even s.val then 0 else n)
def B1 (be : MvPowerSeries (ZMod d) ℂ_[l]) : Prop :=
  ∀ m, MvPowerSeries.coeff m be ∈ Wfrac l
def twist (u : ℂ_[l]) (s : ZMod d) : ℂ_[l] :=
  if Even s.val then u ^ (l ^ s.val) else (u ^ (l ^ s.val))⁻¹
def B2 (be : MvPowerSeries (ZMod d) ℂ_[l]) : Prop :=
  ∀ u : ℂ_[l], u ^ (l ^ d - 1) = 1 → ∀ m : ZMod d →₀ ℕ,
    MvPowerSeries.coeff m be * (m.prod fun s n => twist l d u s ^ n) = MvPowerSeries.coeff m be
def B3 (be : MvPowerSeries (ZMod d) ℂ_[l]) : Prop :=
  ∀ m : ZMod d →₀ ℕ, MvPowerSeries.coeff m be ≠ 0 →
    (bideg d m).1 ≠ 0 ∧ (bideg d m).2 ≠ 0 ∧ bideg d m ≠ (1, 1)
def cobX (be : MvPowerSeries (ZMod d) ℂ_[l]) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l] :=
  MvPowerSeries.subst (fun s : ZMod d => if Even s.val then
      (MvPowerSeries.X (s, 0) + MvPowerSeries.X (s, 1) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l])
      else MvPowerSeries.X (s, 0)) be -
    MvPowerSeries.subst (fun s : ZMod d => (MvPowerSeries.X (s, 0) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l])) be -
    MvPowerSeries.subst (fun s : ZMod d => if Even s.val then
      (MvPowerSeries.X (s, 1) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l]) else MvPowerSeries.X (s, 0)) be
def cobY (be : MvPowerSeries (ZMod d) ℂ_[l]) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l] :=
  MvPowerSeries.subst (fun s : ZMod d => if Even s.val then
      (MvPowerSeries.X (s, 0) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l])
      else MvPowerSeries.X (s, 0) + MvPowerSeries.X (s, 1)) be -
    MvPowerSeries.subst (fun s : ZMod d => (MvPowerSeries.X (s, 0) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l])) be -
    MvPowerSeries.subst (fun s : ZMod d => if Even s.val then
      (MvPowerSeries.X (s, 0) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l]) else MvPowerSeries.X (s, 1)) be
def OverWOne {τ : Type*} (f : MvPowerSeries τ ℂ_[l]) : Prop :=
  (∀ m, MvPowerSeries.coeff m f ∈ Wint l) ∧ MvPowerSeries.constantCoeff f = 1
def B4 (be : MvPowerSeries (ZMod d) ℂ_[l]) : Prop :=
  OverWOne l (MvPowerSeries.subst (jetLogG l d (β := Fin 2)) (expS ℂ_[l] (cobX l d be))) ∧
    OverWOne l (MvPowerSeries.subst (jetLogG l d (β := Fin 2)) (expS ℂ_[l] (cobY l d be)))
end Be
section Kmap
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 : ℕ)
abbrev XZ (Lt : Type) (N0 N1 : ℕ) : Type := (Lt × ℕ × Fin N0) ⊕ (Lt × Fin N0 × Fin N1)
def minorXZ (s : Lt) (p : ℕ) (I : Fin p ↪o Fin N1) : MvPolynomial (XZ Lt N0 N1) ℤ :=
  Matrix.det (Matrix.of fun i k : Fin p => ∑ a : Fin N0,
    MvPolynomial.X (Sum.inl (s, (i : ℕ), a)) * MvPolynomial.X (Sum.inr (s, a, I k)))
def ColChoice (nu : Lt → YoungDiagram) : Type :=
  ∀ (s : Lt) (c : Fin ((nu s).rowLen 0)), Fin ((nu s).colLen c) ↪o Fin N1
def Gxz (nu : Lt → YoungDiagram) (I : ColChoice N1 nu) : MvPolynomial (XZ Lt N0 N1) ℤ :=
  ∏ s, ∏ c : Fin ((nu s).rowLen 0), minorXZ N0 N1 s ((nu s).colLen c) (I s c)
def applyAt0 (l : ℕ) [Fact l.Prime] (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l])
    (P : MvPolynomial (XZ Lt N0 N1) ℤ) : MvPolynomial (Lt × ℕ × Fin N0) ℂ_[l] :=
  ∑ μ ∈ P.support, MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp μ).1
    (((MvPolynomial.coeff μ P : ℤ) : ℂ_[l]) *
      ((Finsupp.sumFinsuppEquivProdFinsupp μ).2.prod fun _ n => (n.factorial : ℂ_[l])) *
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp μ).2 Th)
def KvalGe (l : ℕ) [Fact l.Prime] (nu : Lt → YoungDiagram)
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (B : ℝ) : Prop :=
  ∀ (I : ColChoice N1 nu) (m : Lt × ℕ × Fin N0 →₀ ℕ),
    ‖MvPolynomial.coeff m (applyAt0 N0 N1 l Th (Gxz N0 N1 nu I))‖ ≤ (l : ℝ) ^ (-B)
def nablaX (nu : Lt → YoungDiagram) (J : ColChoice N0 nu) : MvPolynomial (Lt × ℕ × Fin N0) ℤ :=
  ∏ s, ∏ c : Fin ((nu s).rowLen 0), Matrix.det (Matrix.of fun i k : Fin ((nu s).colLen c) =>
    (MvPolynomial.X (s, (i : ℕ), J s c k) : MvPolynomial (Lt × ℕ × Fin N0) ℤ))
def ExpansionCoeffValuationGe (l : ℕ) [Fact l.Prime] (nu : Lt → YoungDiagram)
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (B : ℝ) : Prop :=
  ∀ I : ColChoice N1 nu, ∃ c : ColChoice N0 nu →₀ ℂ_[l], (∀ J, ‖c J‖ ≤ (l : ℝ) ^ (-B)) ∧
    applyAt0 N0 N1 l Th (Gxz N0 N1 nu I) =
      c.sum fun J a => a • MvPolynomial.map (Int.castRingHom ℂ_[l]) (nablaX N0 nu J)
end Kmap
def minorX (R : Type) [CommRing R] (N p : ℕ) (I : Fin p ↪o Fin N) : MvPolynomial (ℕ × Fin N) R :=
  Matrix.det (Matrix.of fun i k : Fin p => MvPolynomial.X ((i : ℕ), I k))
def nablaSpan (R : Type) [CommRing R] (N : ℕ) (nu : YoungDiagram) :
    Submodule R (MvPolynomial (ℕ × Fin N) R) :=
  Submodule.span R (Set.range fun I : ∀ c : Fin (nu.rowLen 0), Fin (nu.colLen c) ↪o Fin N =>
    ∏ c : Fin (nu.rowLen 0), minorX R N (nu.colLen c) (I c))
def MinorProdSpanHasCompl : Prop :=
  ∀ (R : Type) [CommRing R] (N : ℕ) (nu : YoungDiagram),
    ∃ Cm : Submodule R (MvPolynomial (ℕ × Fin N) R), IsCompl (nablaSpan R N nu) Cm
structure Loc where

  J : Formalism.BasicNotions.JetLoc

  rank_lt_alt : J.N0 < J.N1

  nu : ZMod J.d → YoungDiagram
  nu_rows : ∀ s, (nu s).colLen 0 ≤ J.N0

  TT : Finset (ZMod J.d)
namespace Loc
variable (L : Loc)
abbrev l : ℕ := L.J.l
abbrev d : ℕ := L.J.d
abbrev N0 : ℕ := L.J.N0
abbrev N1 : ℕ := L.J.N1
abbrev Th : MvPowerSeries (ZMod L.d × Fin L.N0 × Fin L.N1) ℂ_[L.l] := L.J.Th
def A (s : ZMod L.d) : ℕ := (L.nu s).rowLen 0
def size (s : ZMod L.d) : ℕ := (L.nu s).cells.card
def cap (s : ZMod L.d) : ℕ := if s ∈ L.TT then (L.nu s).rowLen 1 else (L.nu s).rowLen 0
def Dl (s : ZMod L.d) : ℕ := if s ∈ L.TT then L.size s - L.A s else L.size s
def dTop (s : ZMod L.d) : ℕ∞ := ⨅ (e : ℕ) (_ : Odd e ∧ s + (e : ZMod L.d) ∈ L.TT), (e : ℕ∞)
def Wc (s : ZMod L.d) : ℕ :=
  sSup {c : ℕ | ∃ i : ℕ, Odd i ∧ L.l ^ i ≤ L.size (s - (i : ZMod L.d)) ∧ c = L.cap (s - (i : ZMod L.d))}
def topTerm (s : ZMod L.d) : ℝ :=
  ∑' e : ℕ,
    if Odd e ∧ (e : ℕ∞) < L.dTop s then
      max ((L.A s : ℝ) / (L.l : ℝ) ^ e - (L.cap (s + (e : ZMod L.d)) : ℝ)) 0
    else if Odd e ∧ L.dTop s < (e : ℕ∞) then (L.A s : ℝ) / (L.l : ℝ) ^ e
    else 0
def baseTerm (s : ZMod L.d) : ℝ :=
  ∑' e : ℕ,
    if Odd e ∧ (e : ℕ∞) ≠ L.dTop s then
      max ((((L.nu s).rowLen 0 : ℝ) - ((L.nu s).rowLen 1 : ℝ)) / (L.l : ℝ) ^ e -
        (L.cap (s + (e : ZMod L.d)) : ℝ)) 0
    else 0
def FD : ℝ := lpF L.l L.d (fun s => (L.Dl s : ℝ))
def Tht (ep : ℂ_[L.l]) : MvPowerSeries (ZMod L.d × Fin L.N0 × Fin L.N1) ℂ_[L.l] :=
  MvPowerSeries.subst (fun v : ZMod L.d × Fin L.N0 × Fin L.N1 =>
    MvPowerSeries.C ep * jetLogG L.l L.d v) L.Th
def beSum (be : MvPowerSeries (ZMod L.d) ℂ_[L.l]) :
    MvPowerSeries (ZMod L.d × Fin L.N0 × Fin L.N1) ℂ_[L.l] :=
  ∑ a : Fin L.N0, ∑ b : Fin L.N1,
    MvPowerSeries.subst (fun s : ZMod L.d =>
      (MvPowerSeries.X (s, a, b) : MvPowerSeries (ZMod L.d × Fin L.N0 × Fin L.N1) ℂ_[L.l])) be
def B0 (ep : ℂ_[L.l]) (be : MvPowerSeries (ZMod L.d) ℂ_[L.l]) : Prop :=
  ∃ sg : ℂ_[L.l], (sg = 1 ∨ sg = -1) ∧
    ∃ U : MvPowerSeries (ZMod L.d × Fin L.N0 × Fin L.N1) ℂ_[L.l],
      (∀ m, ‖MvPowerSeries.coeff m U‖ ≤ 1) ∧
      L.Tht ep = U * MvPowerSeries.subst (jetLogG L.l L.d (β := Fin L.N0 × Fin L.N1))
        (expS ℂ_[L.l] (sg • L.beSum be))
def AdmB : Prop :=
  ∃ ep : ℂ_[L.l], ‖ep‖ = 1 ∧ ∃ be : MvPowerSeries (ZMod L.d) ℂ_[L.l],
    L.B0 ep be ∧ B1 L.l L.d be ∧ B2 L.l L.d be ∧ B3 L.l L.d be ∧ B4 L.l L.d be
def Inp : Prop := 5 ≤ L.l ∧ Even (L.N0 * L.N1)
def HidaSetting (a : ℝ) : Prop :=
  (L.l : ℝ) ≤ a ∧ (∀ s, (L.size s : ℝ) ≤ a) ∧ 2 * Real.logb L.l a + 2 ≤ (L.N0 : ℝ) - 1
def ThmA (C : ℝ) : Prop :=
  ∀ a : ℝ, L.HidaSetting a →
    KvalGe L.N0 L.N1 L.l L.nu L.Th
      ((∑ s ∈ L.TT, (L.topTerm s - gam L.l * (L.Wc s : ℝ))) + L.FD -
        C * ((L.d : ℝ) * L.N0 * L.N1 * (Real.logb L.l a + 1)))
def Cor (C : ℝ) : Prop :=
  ∀ a : ℝ, L.HidaSetting a →
    ∀ (k : ℕ) (w E : ZMod L.d → ℝ), 3 ≤ k → (∀ s, 0 < w s) →
      (∀ s, 0 ≤ E s ∧ E s ≤ 4 * w s) →
      (∀ s, s ∉ L.TT → (L.Dl s : ℝ) = ((k : ℝ) - 1) * w s + E s) →
      (∀ s, s ∈ L.TT → (L.Dl s : ℝ) = ((k : ℝ) - 1) * w s - 2 * w s + E s) →
      KvalGe L.N0 L.N1 L.l L.nu L.Th
        ((∑ s ∈ L.TT, L.baseTerm s) + lpF L.l L.d (fun s => ((k : ℝ) - 1) * w s) -
          C * (∑ s, w s) / (L.l : ℝ) - gam L.l * (∑ s ∈ L.TT, (L.Wc s : ℝ)) -
          C * ((L.d : ℝ) * L.N0 * L.N1 * (Real.logb L.l a + 1)))
end Loc
structure Loc1 where

  J : Formalism.BasicNotions.JetLoc1

  rank_lt_alt : J.N0 < J.N1

  nu : YoungDiagram
  nu_rows : nu.colLen 0 ≤ J.N0
namespace Loc1
variable (L : Loc1)
abbrev l : ℕ := L.J.l
abbrev N0 : ℕ := L.J.N0
abbrev N1 : ℕ := L.J.N1
abbrev Th : MvPowerSeries (ZMod 1 × Fin L.N0 × Fin L.N1) ℂ_[L.l] := L.J.Th
def Tht (ep0 : ℂ_[L.l]) : MvPowerSeries (ZMod 1 × Fin L.N0 × Fin L.N1) ℂ_[L.l] :=
  MvPowerSeries.subst (fun v : ZMod 1 × Fin L.N0 × Fin L.N1 =>
    MvPowerSeries.C ep0 * jetLogG L.l 1 v) L.Th
def B0 (ep0 : ℂ_[L.l]) (be : MvPowerSeries (ZMod 2) ℂ_[L.l]) : Prop :=
  ∃ ep : ℂ_[L.l], ‖ep‖ = 1 ∧ ∃ sg : ℂ_[L.l], (sg = 1 ∨ sg = -1) ∧
    ∃ U : MvPowerSeries (ZMod 1 × Fin L.N0 × Fin L.N1) ℂ_[L.l],
      (∀ m, ‖MvPowerSeries.coeff m U‖ ≤ 1) ∧
      L.Tht ep0 = U * MvPowerSeries.subst (jetLogG L.l 1 (β := Fin L.N0 × Fin L.N1))
        (expS ℂ_[L.l] ((sg / 2) • ∑ a : Fin L.N0, ∑ b : Fin L.N1,
          MvPowerSeries.subst (fun s : ZMod 2 => if s = 0 then
              (MvPowerSeries.X (0, a, b) : MvPowerSeries (ZMod 1 × Fin L.N0 × Fin L.N1) ℂ_[L.l])
            else MvPowerSeries.C ep * MvPowerSeries.X (0, a, b)) be))
def AdmB : Prop :=
  ∃ ep0 : ℂ_[L.l], ‖ep0‖ = 1 ∧ ∃ be : MvPowerSeries (ZMod 2) ℂ_[L.l],
    L.B0 ep0 be ∧ B1 L.l 2 be ∧ B2 L.l 2 be ∧ B3 L.l 2 be ∧ B4 L.l 2 be
def Inp : Prop := 5 ≤ L.l ∧ Even (L.N0 * L.N1)
def HidaSetting (a : ℝ) : Prop :=
  (L.l : ℝ) ≤ a ∧ (L.nu.cells.card : ℝ) ≤ a
def ThmOne (C : ℝ) : Prop :=
  ∀ a : ℝ, L.HidaSetting a →
    KvalGe L.N0 L.N1 L.l (fun _ : ZMod 1 => L.nu) L.Th
      (rho L.l * (L.nu.cells.card : ℝ) - C * ((L.N0 : ℝ) * L.N1 * (Real.logb L.l a + 1)))
end Loc1
def Conclusion4 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d] (N0 N1 : ℕ) (nu : ZMod d → YoungDiagram)
    (Th : MvPowerSeries (ZMod d × Fin N0 × Fin N1) ℂ_[l]) (B : ℝ),
    KvalGe N0 N1 l nu Th B ↔ ExpansionCoeffValuationGe N0 N1 l nu Th B
def ExportAllConjugates (C : ℝ) : Prop :=
  (∀ L : Loc, L.AdmB → L.ThmA C ∧ L.Cor C) ∧ ∀ L : Loc1, L.AdmB → L.ThmOne C
def RealisationStatementAll : Prop := MinorProdSpanHasCompl → (∃ C : ℝ, ExportAllConjugates C) ∧ Conclusion4
structure Prov (D : Formalism.BasicNotions.D7) where

  nu : ∀ i : D.jet.Sit, ZMod (D.jet.loc i).d → YoungDiagram
  nu_rows : ∀ i s, (nu i s).colLen 0 ≤ (D.jet.loc i).N0

  TT : ∀ i : D.jet.Sit, Finset (ZMod (D.jet.loc i).d)

  nu1 : D.jet.Sit1 → YoungDiagram
  oneLetterPartitionColumnBound : ∀ i, (nu1 i).colLen 0 ≤ (D.jet.loc1 i).N0
theorem N_pred_lt (R : Formalism.BasicNotions.Ranks) (j : ℕ) (h : 1 ≤ j) : R.N (j - 1) < R.N j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Formalism.BasicNotions.Ranks.N, Nat.add_sub_cancel]
  nlinarith [Nat.zero_le R.t]
def Prov.loc {D : Formalism.BasicNotions.D7} (X : Prov D) (i : D.jet.Sit) : Loc where
  J := D.jet.loc i
  rank_lt_alt := by rw [D.jet.N0_eq i, D.jet.N1_eq_exponentN1 i]; exact N_pred_lt D.R _ (D.jet.j_mem i).1
  nu := X.nu i
  nu_rows := X.nu_rows i
  TT := X.TT i
def Prov.loc1 {D : Formalism.BasicNotions.D7} (X : Prov D) (i : D.jet.Sit1) : Loc1 where
  J := D.jet.loc1 i
  rank_lt_alt := by rw [D.jet.firstJet_lowerRank_eq i, D.jet.firstJet_upperRank_eq i]; exact N_pred_lt D.R _ (D.jet.firstJetIndex_mem_range i).1
  nu := X.nu1 i
  nu_rows := X.oneLetterPartitionColumnBound i
section OneRecord
variable (D : Formalism.BasicNotions.D7) (X : Prov D)
def adm1 : Prop := ∀ i, (X.loc i).Inp → (X.loc i).AdmB
def adm2 : Prop := MinorProdSpanHasCompl
def adm3 : Prop := ∀ i, (X.loc1 i).Inp → (X.loc1 i).AdmB
def admitted : Prop := adm1 D X ∧ adm2 ∧ adm3 D X
def Conclusion1 (C : ℝ) : Prop := ∀ i, 5 ≤ (X.loc i).l → (X.loc i).ThmA C
def Conclusion2 (C : ℝ) : Prop := ∀ i, 5 ≤ (X.loc i).l → (X.loc i).Cor C
def PointsLemma (C : ℝ) : Prop := ∀ i, 5 ≤ (X.loc1 i).l → (X.loc1 i).ThmOne C
def Stmt (C : ℝ) : Prop := admitted D X → Conclusion1 D X C ∧ Conclusion2 D X C ∧ PointsLemma D X C ∧ Conclusion4
end OneRecord
abbrev ProvF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Type :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), Prov (Fm.D x i)
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)
def AdmF : Prop := adm2 ∧ ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), admitted (Fm.D x i) (XF x hx i)
def Conclusion1Family (C : ℝ) : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Conclusion1 (Fm.D x i) (XF x hx i) C
def Conclusion2Family (C : ℝ) : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Conclusion2 (Fm.D x i) (XF x hx i) C
def Conclusion3Family (C : ℝ) : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), PointsLemma (Fm.D x i) (XF x hx i) C
def ErrorExponentStatement (C : ℝ) : Prop :=
  adm2 → (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), admitted (Fm.D x i) (XF x hx i) →
    Conclusion1 (Fm.D x i) (XF x hx i) C ∧ Conclusion2 (Fm.D x i) (XF x hx i) C ∧ PointsLemma (Fm.D x i) (XF x hx i) C) ∧ Conclusion4
end Family
def KudlaFamilyStatement (C : ℝ) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (_CH : ℝ) : Prop :=
  ∀ XF : ProvF Fm, ErrorExponentStatement Fm XF C
def ClosedAbsoluteShare (𝒞 : Formalism.MainNotions.FamClass) : Prop :=
  ∃ C : ℝ, Formalism.MainNotions.Closed 𝒞 (fun Fm CH => KudlaFamilyStatement C Fm CH)
end Formalism.MainNotions.product_zeroth_first_parts
end


