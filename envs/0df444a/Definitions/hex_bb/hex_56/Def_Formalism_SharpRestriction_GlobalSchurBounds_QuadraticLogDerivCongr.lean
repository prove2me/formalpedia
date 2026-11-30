-- Prove2me | Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:06:14.692716+00:00
-- url     : https://prove2.me/theorems/bb561598-7193-573e-87e5-3873252bdc1e
-- title:
--   Quadratic Log Deriv Congr
-- statement:
--   Definitions and structural lemmas for Quadratic Log Deriv Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_44.hex_9e.Thm_Formalism_HC_Frame_val_ofNat_of_lt
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
def hOfNat (e : Formalism.HC.Frame) (n : ℕ) : e.A := e.ofNat n
theorem hval_hOfNat (e : Formalism.HC.Frame) (n : ℕ) (hn : n < e.ord) : hval e (hOfNat e n) = n := e.val_ofNat_of_lt hn
theorem hOfNat_hval (e : Formalism.HC.Frame) (h : e.A) : hOfNat e (hval e h) = h := e.ofNat_val h
theorem card_HA (e : Formalism.HC.Frame) : Fintype.card e.A = e.ord := e.card_A
variable {eps : ℝ} (Fm : FamP eps) (x : ℝ)
def eqTT (i : Fm.Ix x) : (Fm.D x i).host.TT ≃ ↥(Fm.TTn x) :=
  Equiv.ofBijective
    (fun t => ⟨(t : (Fm.D x i).R.A).val, by
      rw [← Fm.TT_eq x i]; exact Finset.mem_image_of_mem _ t.2⟩)
    ⟨fun a b h => Subtype.ext (Formalism.HC.Frame.A.val_injective _ (congrArg Subtype.val h)),
     fun τ => by
      obtain ⟨n, hn⟩ := τ
      have hn' : n ∈ (Fm.D x i).host.TT.image Formalism.HC.Frame.A.val := by rw [Fm.TT_eq x i]; exact hn
      obtain ⟨s, hs, hsn⟩ := Finset.mem_image.mp hn'
      exact ⟨⟨s, hs⟩, Subtype.ext hsn⟩⟩
theorem TTn_lt (i : Fm.Ix x) {n : ℕ} (hn : n ∈ Fm.TTn x) : n < (Fm.D x i).R.ord := by
  rw [← Fm.TT_eq x i, Finset.mem_image] at hn
  obtain ⟨s, -, rfl⟩ := hn
  exact Formalism.HC.Frame.A.val_lt _
variable {x}
def quadraticLogDerivL (d : ℕ) (hd : d.Prime) (s : ℂ) : ℝ :=
  haveI : Fact d.Prime := ⟨hd⟩
  haveI : NeZero d := ⟨hd.ne_zero⟩
  (deriv (DirichletCharacter.LFunction ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ))) s /
    DirichletCharacter.LFunction ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) s).re
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
section AtRecord
variable {D : D7} (L : SizeData₂ D)
def IOsum : ℝ := ∑ w ∈ L.supp, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * L.io w
def lgG (D : D7) : ℝ := Real.log ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ))
def Count_at (C : ℝ) : Prop :=
  ∀ u, ((∑ j ∈ SizeData₂.lifts D, (1 / (D.R.f : ℝ)) * ∑ τ : D.what₂.Tau, Real.log (wj D j τ * D.host.v / Real.pi)) +
        (D.R.m : ℝ) * lgG D - C * (L.La + (D.R.m : ℝ) ^ 2 * L.La / D.R.k) ≤ Real.log ((D.mem u).A.T : ℝ)) ∧
    Real.log ((D.mem u).A.T : ℝ) ≤ C * D.R.m * L.sc.L ∧
    ∀ u', |Real.log ((D.mem u).A.T : ℝ) - Real.log ((D.mem u').A.T : ℝ)| ≤ C * Real.log D.R.k
def SlopesM_at (C : ℝ) : Prop :=
  ∀ u, -(C * D.host.TT.card * L.sc.a * L.La * (1 + (D.R.m : ℝ) / D.R.k)) ≤ ((D.fm u).lat 0).mu ∧
    ((D.fm u).lat 0).muMax ≤ C * D.host.TT.card * L.sc.a * L.La
def LoU (C : ℝ) (u : D.what₂.Word) : ℝ :=
  C * IOsum L + C * D.host.TT.card * D.R.m * (L.sc.a / D.R.k + L.sc.b') * Real.log ((D.mem u).A.T : ℝ) +
    C * L.sc.X'' D.R.n + 1
def SlopesN_at (C : ℝ) : Prop :=
  ∀ u, (D.div.Nu u).muMax ≤ ((D.fm u).lat 0).muMax + L.Ga + L.Fo - L.Ee u + C * D.R.m * L.B0 ∧
    ((D.fm u).lat 0).mu + L.Ga + L.Fo - L.Ee u - LoU L C u ≤ (D.div.Nu u).mu
def Lat_at (D : D7) : Prop :=
  (∀ u, 0 < (D.div.Nu u).rank ∧ (D.div.Nu u).mu ≤ (D.div.Nu u).muMax) ∧ D.div.RR.muMinDual = -D.div.RR.muMax
def Frame_at (D : D7) (etaB eB : ℝ) : Prop :=
  ∃ η e : ℝ, 0 ≤ η ∧ η ≤ etaB ∧ 0 ≤ e ∧ e ≤ eB ∧
    ∀ HH : ℝ, sFrame D.div.Nu D.div.h - D.div.RR.muMinDual ≤ HH → 0 < HH →
      sFrame D.div.Nu D.div.h - Real.log (Fintype.card D.what₂.Word : ℝ) -
        (1 - D.what₂.delp)⁻¹ * (4 * uFrame D.div.Nu D.div.h * Real.log (1 + HH / uFrame D.div.Nu D.div.h) +
          (η + 4 * Real.sqrt e) * HH) ≤ D.div.RR.muDual
structure Reads (e : Formalism.HC.Frame) (m : ℕ) (TT : Finset e.A) (a : e.A → ℝ) (w : Fin m → E0 × e.A → ℝ) : Prop where
  he : D.R.toFrame = e
  hm : D.R.m = m
  hTT : ∀ h, h ∈ TT ↔ hval e h ∈ D.host.TT.image Formalism.HC.Frame.A.val
  ha : ∀ (t : D.host.TT) h, hval e h = (t : D.R.A).val → a h = (L.aT t : ℝ)
  hw : ∀ (j : Fin m) (g : E0 × e.A) (τ : D.what₂.Tau),
    gcode _ ((D.eTau τ : D.R.Psi) : D.R.GG) = mcode e g → w j g = wj D (j.val + 1) τ
def Loss_at (C eL : ℝ) : Prop :=
  IOsum L ≤ C * D.host.TT.card * D.R.m * L.sc.b * L.sc.x ^ (eL * L.sc.eps) ∧
  ∀ (e : Formalism.HC.Frame) (m : ℕ) (AD : ArithData e.A) (N : ℕ) (TT : Finset e.A) (a : e.A → ℝ)
    (w : Fin m → E0 × e.A → ℝ), Reads L e m TT a w → HEq AD (arithOf D.host.toHostRaw) →
    (∀ j t ρ, t ∈ TT → InPhi ρ → a t / w j ρ ≤ N) →
    (∑ t ∈ TT, ∑ j : Fin m, ASK AD N (a t) t (w j)) - L.Ga ≤
      C * D.host.TT.card * D.R.m * L.sc.b * L.sc.x ^ (eL * L.sc.eps)
def Nodes_at : Prop :=
  ∀ (e : Formalism.HC.Frame) (m : ℕ) (T2 : Finset e.A) (u0 : e.A) (w : Fin m → E0 × e.A → ℝ), D.R.toFrame = e → D.R.m = m →
    (∀ h, h ∈ T2 ↔ ∃ s ∈ D.host.T2, h = (e).dig s) → D.host.u0.val = hval e u0 →
    (∀ (j : Fin m) (g : E0 × e.A) (τ : D.what₂.Tau),
      gcode _ ((D.eTau τ : D.R.Psi) : D.R.GG) = mcode e g → w j g = wj D (j.val + 1) τ) →
    (∀ j g, (¬ ∃ τ : D.what₂.Tau, gcode _ ((D.eTau τ : D.R.Psi) : D.R.GG) = mcode e g) → w j g = 1) →
    (∀ j ρ, InPhi ρ → 1 ≤ w j ρ) ∧
    (∀ j ρ, IsThickAt T2 u0 ρ → L.sc.b ≤ w j ρ ∧ w j ρ ≤ L.sc.b + L.etaSz + 1) ∧
    (∀ j ρ, InPhi ρ → ¬ IsThickAt T2 u0 ρ → w j ρ ≤ 2 * L.sc.b')
def Char_at (x eps c6 C5 : ℝ) : Prop :=
  ∀ (e : Formalism.HC.Frame) (AD : ArithData e.A), D.R.toFrame = e → HEq AD (arithOf D.host.toHostRaw) →
    ∃ ell : AddChar (E0 × e.A) ℂ → ℂ,
      (∀ ψ : AddChar (E0 × e.A) ℂ, ψ ≠ 0 → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        (∀ n : ℕ, n ≠ 0 → χ (n : ZMod N) = primVal AD ψ n) → ell ψ = GlobalTheoryTheory.logDerivativeAtOne χ) ∧
      L.logDerivativeAtOne = (ell chC).re ∧
      (ChThin_at D x eps c6 →
        ThinScales AD ell (Real.exp (x ^ (eps / 3))) (Real.exp (-(c6 * x ^ (eps / 8))))) ∧
      (ChQD_at D x eps C5 → ValuesAtX AD ell x eps C5)
def Win_at (eK c6 : ℝ) : Prop :=
  (D.R.m : ℝ) ≤ L.sc.x ^ ((1 : ℝ) / 2 + L.sc.eps / 2) ∧ L.sc.x * D.R.m ≤ D.R.k ∧
  (D.R.k : ℝ) ≤ L.sc.x ^ eK ∧ (D.R.k : ℝ) ≤ L.sc.a ∧
  0 ≤ L.La ∧ L.La ≤ 2 * L.sc.x ^ L.sc.eps ∧
  D.R.k * L.sc.b' ≤ L.sc.a ∧ L.sc.X'' D.R.n ≤ L.sc.a ∧
  (∀ t, (L.aT t : ℝ) ≤ 2 * L.sc.a) ∧
  Real.log (Fintype.card D.what₂.Word : ℝ) ≤ ((D.R.k : ℝ) - 3) * Real.log 2 ∧
  2 * (D.R.f : ℝ) * (L.sc.x + 1) * Real.exp (-(c6 * L.sc.x ^ (L.sc.eps / 8))) ≤ 1 / L.sc.x ∧
  6 * (D.R.f : ℝ) * (L.sc.x + 1) * (L.etaSz + 1) ≤ L.sc.b / L.sc.x ∧
  L.sc.x ^ ((1 : ℝ) / 2 - L.sc.eps) ≤ D.R.m ∧
  (D.R.k : ℝ) ≤ (D.R.n : ℝ) ^ 2 * L.sc.x ^ ((1 : ℝ) / 2 - L.sc.eps) ∧
  L.sc.x ^ (-L.sc.eps) ≤ (D.host.T2.card : ℝ) / D.R.n ∧
  (∀ t, |(L.aT t : ℝ) / L.sc.b - L.sc.x| ≤ 1) ∧
  0 < D.host.v
end AtRecord
section Family
variable {eps : ℝ} (Fm : FamP eps)
def CountF : Prop := ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, Count_at (Fm.L x i) C
def SlopesMF : Prop := ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, SlopesM_at (Fm.L x i) C
def SlopesNF : Prop := ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, SlopesN_at (Fm.L x i) C
def LatF : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Lat_at (Fm.D x i)
def NodesF : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Nodes_at (Fm.L x i)
def FrameF (CH : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∃ etaB eB : ℝ, 0 ≤ etaB ∧ 0 ≤ eB ∧ eB ≤ 1 / 4 ∧
    (etaB + 4 * Real.sqrt eB) * x ^ CH ≤ 6 ∧ ∀ i : Fm.Ix x, Frame_at (Fm.D x i) etaB eB
def LossF (eL : ℝ) : Prop :=
  ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x ≥ x0, x ∈ Fm.Win → ∃ (i0 : Fm.Ix x) (av bv : ℕ → ℤ),
    (∀ t ∈ Fm.TTn x, aWin (Fm.L x i0) (av t) ∧ (Fm.L x i0).sc.b' ≤ (bv t : ℝ) ∧ (bv t : ℝ) ≤ Fm.bTop x) ∧
    ∀ i : Fm.Ix x, (∀ t : (Fm.D x i).host.TT,
        (Fm.L x i).aT t = av (t : (Fm.D x i).R.A).val ∧
        (Fm.L x i).bT t = bv (t : (Fm.D x i).R.A).val) → Loss_at (Fm.L x i) C eL
def CharF : Prop :=
  ∀ c6 C5 : ℝ, ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Char_at (Fm.L x i) x eps c6 C5
def WinF : Prop :=
  ∀ c6 : ℝ, 0 < c6 → ∃ eK x0 : ℝ, 0 ≤ eK ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, Win_at (Fm.L x i) eK c6
end Family
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
theorem card_PhiSet (e : Formalism.HC.Frame) : (PhiSet (H := e.A)).card = 2 * e.ord := by
  have h : PhiSet (H := e.A) =
      (Finset.univ : Finset (ZMod 2 × e.A)).image (fun p => (((0 : ZMod 2), p.1), p.2)) := by
    ext g
    simp only [PhiSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, InPhi]
    constructor
    · intro hg
      exact ⟨(g.1.2, g.2), Prod.ext (Prod.ext hg.symm rfl) rfl⟩
    · rintro ⟨p, rfl⟩
      rfl
  rw [h, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, card_HA]
  · intro p p' hp
    simp only [Prod.mk.injEq, true_and] at hp
    exact Prod.ext hp.1 hp.2
def plMap (D : D7) (e : Formalism.HC.Frame) (τ : D.what₂.Tau) : E0 × e.A :=
  ((gcode _ ((D.eTau τ : D.R.Psi) : D.R.GG)).1, hOfNat e (gcode _ ((D.eTau τ : D.R.Psi) : D.R.GG)).2)
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
structure Mod (Fm : FamP eps) (x : ℝ) where
  i0 : Fm.Ix x
  av : ℕ → ℤ
  bv : ℕ → ℤ
  pt : (Fm.D x i0).R.A → Fm.Ix x
  point_base_value : ∀ u0, (Fm.D x (pt u0)).host.u0.val = hval _ u0
  pt_w : ∀ u0 (t : (Fm.D x (pt u0)).host.TT),
    (Fm.L x (pt u0)).aT t = av (t : (Fm.D x (pt u0)).R.A).val ∧
    (Fm.L x (pt u0)).bT t = bv (t : (Fm.D x (pt u0)).R.A).val
namespace Mod
variable (M : Mod Fm x)
abbrev e : Formalism.HC.Frame := (Fm.D x M.i0).R.toFrame
abbrev m : ℕ := (Fm.D x M.i0).R.m
abbrev f : ℕ := (Fm.D x M.i0).R.f
abbrev q : ℕ := (Fm.D x M.i0).host.q
abbrev d : ℕ := (Fm.D x M.i0).host.d
abbrev AD : ArithData M.e.A := arithOf (Fm.D x M.i0).host.toHostRaw
instance : Fact M.q.Prime := ⟨(Fm.D x M.i0).host.hyp.1⟩
instance : Fact M.d.Prime := ⟨(Fm.D x M.i0).host.hyp.2.1⟩
open Classical in

def w (u0 : M.e.A) (j : Fin M.m) (g : E0 × M.e.A) : ℝ :=
  if h : ∃ τ : (Fm.D x (M.pt u0)).what₂.Tau,
      gcode _ (((Fm.D x (M.pt u0)).eTau τ : (Fm.D x (M.pt u0)).R.Psi) : (Fm.D x (M.pt u0)).R.GG) = mcode M.e g
  then wj (Fm.D x (M.pt u0)) (j.val + 1) h.choose else 1
def TT : Finset M.e.A := Finset.univ.filter (fun h => hval M.e h ∈ Fm.TTn x)
def T2 : Finset M.e.A := (Fm.D x M.i0).host.T2.image M.e.dig
def a (h : M.e.A) : ℝ := (M.av (hval M.e h) : ℝ)
theorem mem_TT (h : M.e.A) : h ∈ M.TT ↔ hval M.e h ∈ Fm.TTn x := by simp [TT]
def eT : ↥(Fm.TTn x) ≃ ↥M.TT where
  toFun τ := ⟨hOfNat M.e τ.1, by
    rw [mem_TT, hval_hOfNat _ _ (TTn_lt Fm x M.i0 τ.2)]; exact τ.2⟩
  invFun h := ⟨hval M.e h.1, (M.mem_TT h.1).mp h.2⟩
  left_inv τ := Subtype.ext (hval_hOfNat _ _ (TTn_lt Fm x M.i0 τ.2))
  right_inv h := Subtype.ext (hOfNat_hval _ _)
def eP : Fin M.f ≃ ↥(PhiSet (H := M.e.A)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_PhiSet]; rfl)).symm
def data (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ) :
    Data M.e.A (fun u0 => (Fm.D x (M.pt u0)).what₂.Word) ↥(Fm.TTn x) M.m M.f where
  x := x
  ε := eps
  a := (Fm.L x M.i0).sc.a
  b := (Fm.L x M.i0).sc.b
  b' := (Fm.L x M.i0).sc.b'
  k := ((Fm.D x M.i0).R.k : ℝ)
  L := (Fm.L x M.i0).sc.L
  La := (Fm.L x M.i0).La
  B0 := (Fm.L x M.i0).B0
  Nc := (Fm.L x M.i0).Nc
  gam := Real.eulerMascheroniConstant
  LpL := (Fm.L x M.i0).logDerivativeAtOne
  v := (Fm.D x M.i0).host.v
  lg := lgG (Fm.D x M.i0)
  logGam := Real.log (GamL (Fm.L x M.i0))
  aT τ := (M.av τ.1 : ℝ)
  w u0 j ρ := M.w u0 j (M.eP ρ).1
  d u0 u := (((Fm.D x (M.pt u0)).div.Nu u).rank : ℝ)
  T u0 u := (((Fm.D x (M.pt u0)).mem u).A.T : ℝ)
  muN u0 u := ((Fm.D x (M.pt u0)).div.Nu u).mu
  muMaxN u0 u := ((Fm.D x (M.pt u0)).div.Nu u).muMax
  h u0 u := (Fm.D x (M.pt u0)).div.h u
  muM u0 u := (((Fm.D x (M.pt u0)).fm u).lat 0).mu
  muMaxM u0 u := (((Fm.D x (M.pt u0)).fm u).lat 0).muMax
  EeJ u0 u j := ∑ w ∈ (Fm.L x (M.pt u0)).supp, SizeData₂.sz w ((Fm.L x (M.pt u0)).E u (j.val + 1) w)
  muCC u0 := (Fm.D x (M.pt u0)).div.RR.muDual
  muMinCC u0 := (Fm.D x (M.pt u0)).div.RR.muMinDual
  Fo u0 := (Fm.L x (M.pt u0)).Fo
  Ga u0 := (Fm.L x (M.pt u0)).Ga
  Ta u0 := ∑ w ∈ (Fm.L x (M.pt u0)).supp, SizeData₂.sz w ((Fm.L x (M.pt u0)).tau w)
  ASK u0 := ∑ t ∈ M.TT, ∑ j : Fin M.m, ASK M.AD N (M.a t) t (M.w u0 j)
  IO u0 := IOsum (Fm.L x (M.pt u0))
  HH _ := x ^ CH * (Fm.L x M.i0).sc.b
  del u0 := (Fm.D x (M.pt u0)).what₂.delp
  η := ηv
  e := ev
  delBar := Real.exp (-(x ^ (Fm.ez / 7)))
  etaBar := etaB
  eBar := eB
end Mod
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
namespace Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x) (u0 : M.e.A)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
end Mod
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
namespace Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
end Mod
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
def mkC (Cd Cabs Cc Cs C1 Cl eL CH : ℝ) : Consts := ⟨Cd, Cabs, Cd, Cd, Cc, Cs, C1, Cl, eL, CH⟩
variable {eps : ℝ}
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
def gOfM (e : Formalism.HC.Frame) (ρ : E0 × e.A) : e.GG := ((if ρ.1.2 = 0 then 1 else -1, 1), e.iota ρ.2)
def NumN_at {D : D7} (L : SizeData₂ D) : Prop :=
  1 ≤ L.sc.w'' D.R.n ∧ 1 ≤ L.sc.b' ∧ L.sc.w'' D.R.n + L.etaSz ≤ 2 * L.sc.b' ∧
  ∀ t, (L.bT t : ℝ) + L.sc.b' / L.sc.x + L.etaSz ≤ 2 * L.sc.b'
def RRRankF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, 0 < (Fm.D x i).div.RR.rank
section WinParts
variable {D : D7} {L : SizeData₂ D}
end WinParts
section WinLarge
variable {D : D7} {L : SizeData₂ D}
def XL (s : Scale) (c6 : ℝ) : Prop :=
  3 ≤ s.x ∧ s.x ^ (5 : ℝ) ≤ Real.exp (1 * s.x ^ (s.eps / 3)) ∧
  s.x ^ (7 : ℝ) ≤ Real.exp (c6 * s.x ^ (s.eps / 8)) ∧ s.x ^ (9 : ℝ) ≤ Real.exp (1 * s.x ^ s.eps) ∧
  s.x ^ (5 : ℝ) ≤ Real.exp (1 / 2 * s.x ^ s.eps) ∧ 2 ≤ s.x ^ (s.eps - (s.eps / 5 + s.eps / 100))
end WinLarge
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions
section
variable {D : D7} {L : SizeData₂ D}
end
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions
open Formalism.MainNotions.Lnk
end Formalism.MainNotions
end


