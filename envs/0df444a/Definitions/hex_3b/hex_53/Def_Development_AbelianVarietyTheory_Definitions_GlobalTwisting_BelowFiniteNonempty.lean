-- Prove2me | Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:48:21.791301+00:00
-- url     : https://prove2.me/theorems/3b537fe8-f552-5e4b-8303-28d245aceb79
-- title:
--   Below Finite Nonempty
-- statement:
--   Definitions and structural lemmas for Below Finite Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/BelowFiniteNonempty.lean

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
namespace GlobalTheory.KerT
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox JetsIn moveScal)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (A : Amb X) (u : Pr.Word) (i j : ℕ)
def ker (N : Submodule (𝓞 X.E) (Sp X.E (R.N i))) (fr : Frs X.E (R.N i) (rowSG Pr sel mu))
    (N' : Submodule (𝓞 X.E) (Sp X.E (R.N j))) (fr' : Frs X.E (R.N j) (rowSG Pr sel mu)) (Ξ : HomE X.E (R.N i) (R.N j) → X.K) :
    VV X.K (W.lamTrue u i) →ₗ[X.K] VV X.K (W.lamTrue u j) :=
  kerOf (stepT W Ch sel mu cst A u i (W.lamTrue u j)) (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) N fr N' fr' Ξ
def term {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E (R.N i) (Pr.vT u) SG)
    (fr : Frs X.E (R.N i) (rowSG Pr sel mu)) (d' : DecoSet X.E (R.N j) (Pr.vT u) SG') (fr' : Frs X.E (R.N j) (rowSG Pr sel mu))
    (Ξ₀ : HomE X.E (R.N i) (R.N j) → X.K) : VV X.K (W.lamTrue u i) →ₗ[X.K] VV X.K (W.lamTrue u j) :=
  ker W Ch sel mu cst A u i j d.1.N fr d'.1.N fr' fun x => phiT X.K d.1 d'.1 x * Ξ₀ x
def InBoxOfRowSelection {a b : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (Ξ₀ : HomE X.E a b → X.K) : Prop :=
  InBox (rowSG Pr sel mu) (cAof sel mu cst) (cBof sel mu cst u) N N' Ξ₀
abbrev Framed {n : ℕ} {SB : Finset (HeightOneSpectrum (𝓞 X.E))} (N : Submodule (𝓞 X.E) (Sp X.E n)) (fr : Frs X.E n SB) : Prop :=
  GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation.IsFrames N fr
def JetsAll : Prop :=
  ∀ (N : Submodule (𝓞 X.E) (Sp X.E (R.N i))) (N' : Submodule (𝓞 X.E) (Sp X.E (R.N j))), IsSdLat N → IsSdLat N' →
    JetsIn A (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) (W.lamTrue u i) (nuLast W u i) N N'
def MoveStep : Prop :=
  ∀ (N₁ N₂ : Submodule (𝓞 X.E) (Sp X.E (R.N i))) (N₁' N₂' : Submodule (𝓞 X.E) (Sp X.E (R.N j)))
    (fr : Frs X.E (R.N i) (rowSG Pr sel mu)) (fr' : Frs X.E (R.N j) (rowSG Pr sel mu)) (Ξ : HomE X.E (R.N i) (R.N j) → X.K),
    IsSdLat N₁ → IsSdLat N₂ → IsSdLat N₁' → IsSdLat N₂' → AgreeOff (Pr.T u) N₁ N₂ → AgreeOff (Pr.T u) N₁' N₂' →
    InBox (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) N₁ N₁' Ξ →
    InBox (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) N₂ N₂' Ξ →
    ker W Ch sel mu cst A u i j N₁ fr N₁' fr' Ξ = moveScal Ch mu u i N₁ N₂ N₁' N₂' • ker W Ch sel mu cst A u i j N₂ fr N₂' fr' Ξ
def RatStep : Prop :=
  ThEquivP (stepT W Ch sel mu cst A u i (W.lamTrue u j)) (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u)
    ((rhoVr X.emb (W.lamTrue u i)).comp (ufGL X.E (R.N i))) ((rhoVr X.emb (W.lamTrue u j)).comp (ufGL X.E (R.N j)))
def RatTerm : Prop :=
  ∀ {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E (R.N i) (Pr.vT u) SG) (fr : Frs X.E (R.N i) (rowSG Pr sel mu))
    (d' : DecoSet X.E (R.N j) (Pr.vT u) SG') (fr' : Frs X.E (R.N j) (rowSG Pr sel mu)) (Ξ₀ : HomE X.E (R.N i) (R.N j) → X.K)
    (γ : UF X.E (R.N i)) (γ' : UF X.E (R.N j)), InBoxOfRowSelection sel mu cst u d.1.N d'.1.N Ξ₀ →
    term W Ch sel mu cst A u i j (((γ, 1) : UF X.E (R.N i) × GLG X.E (R.N i) SG) • d) (fun P => γ.1 * fr P)
        (((γ', 1) : UF X.E (R.N j) × GLG X.E (R.N j) SG') • d') (fun P => γ'.1 * fr' P)
        (fun x => Ξ₀ (γ'.1.symm.toLinearMap ∘ₗ x ∘ₗ γ.1.toLinearMap)) =
      (rhoVr X.emb (W.lamTrue u j) (ufGL X.E (R.N j) γ')) ∘ₗ term W Ch sel mu cst A u i j d fr d' fr' Ξ₀ ∘ₗ
        (rhoVr X.emb (W.lamTrue u i) (ufGL X.E (R.N i) γ⁻¹))
def UKTerm : Prop :=
  ∀ {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E (R.N i) (Pr.vT u) SG) (fr : Frs X.E (R.N i) (rowSG Pr sel mu))
    (d' : DecoSet X.E (R.N j) (Pr.vT u) SG') (fr' : Frs X.E (R.N j) (rowSG Pr sel mu)) (Ξ₀ : HomE X.E (R.N i) (R.N j) → X.K)
    (P : Pr.vT u) (y : VV X.K (W.lamTrue u i)), MoveHyp (Pr.vT u) SG P → MoveHyp (Pr.vT u) SG' P →
    InBoxOfRowSelection sel mu cst u d.1.N d'.1.N Ξ₀ →
    (∑ᶠ d₁ ∈ {d₁ : DecoSet X.E (R.N j) (Pr.vT u) SG' | d'.1.IsUp P (Pr.T u : 𝓞 X.E) d₁.1},
        term W Ch sel mu cst A u i j d fr d₁ fr' Ξ₀ y) =
      ((Pr.T u : X.K) ^ ((R.t + 1) / 2)) •
        ∑ᶠ d₀ ∈ {d₀ : DecoSet X.E (R.N i) (Pr.vT u) SG | d₀.1.IsUp P (Pr.T u : 𝓞 X.E) d.1},
          term W Ch sel mu cst A u i j d₀ fr d' fr' Ξ₀ y
def valAt (w : HeightOneSpectrum (𝓞 X.K)) {n : ℕ} (lam : X.Tau → DomWeight n) (L : Submodule (𝓞 X.E) (Sp X.E n)) :
    Submodule (𝓞 X.K) (VV X.K lam) := localization₂ w.asIdeal (delAtr X.emb lam L)
def BarTerm (w : HeightOneSpectrum (𝓞 X.K)) : Prop :=
  ∀ {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E (R.N i) (Pr.vT u) SG) (fr : Frs X.E (R.N i) (rowSG Pr sel mu))
    (d' : DecoSet X.E (R.N j) (Pr.vT u) SG') (fr' : Frs X.E (R.N j) (rowSG Pr sel mu)) (Ξ₀ : HomE X.E (R.N i) (R.N j) → X.K),
    Framed d.1.N fr → Framed d'.1.N fr' → InBoxOfRowSelection sel mu cst u d.1.N d'.1.N Ξ₀ → (∀ x, w.valuation X.K (Ξ₀ x) ≤ 1) →
    ∀ y ∈ valAt w (W.lamTrue u i) d.1.Lsh, ∃ y' ∈ valAt w (W.lamTrue u j) d'.1.Lsh,
      term W Ch sel mu cst A u i j d fr d' fr' Ξ₀ y = ((Pr.T u : X.K) ^ (X.f * ((R.t + 1) / 2))) • y'
def PTerm (w : HeightOneSpectrum (𝓞 X.K)) : Prop :=
  ∀ {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E (R.N i) (Pr.vT u) SG) (fr : Frs X.E (R.N i) (rowSG Pr sel mu))
    (d' : DecoSet X.E (R.N j) (Pr.vT u) SG') (fr' : Frs X.E (R.N j) (rowSG Pr sel mu)) (Ξ₀ : HomE X.E (R.N i) (R.N j) → X.K),
    Framed d.1.N fr → Framed d'.1.N fr' → InBoxOfRowSelection sel mu cst u d.1.N d'.1.N Ξ₀ → (∀ x, w.valuation X.K (Ξ₀ x) ≤ 1) →
    ∀ y ∈ valAt w (W.lamTrue u i) d.1.Lsh,
      ((Pr.T u : X.K) ^ (((X.f * R.N i : ℕ) : ℤ) - ∑ τ, (W.lamTrue u j τ).detShift)) •
        term W Ch sel mu cst A u i j d fr d' fr' Ξ₀ y ∈ valAt w (W.lamTrue u j) d'.1.L
def StdOnly {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E (R.N i) (Pr.vT u) SG)
    (d' : DecoSet X.E (R.N j) (Pr.vT u) SG') : Prop :=
  GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable.StdAtT d.1 ∧ GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable.StdAtT d'.1
def AlcoveAt : Prop :=
  ∀ τ (a b : Fin (R.N j)), 2 * ((W.lamTrue u j τ).w a - (W.lamTrue u j τ).w b + (R.N j : ℤ)) < (Pr.T u : ℤ)
structure Hyp (Z : Dat) {H : D7} (s : Seam H Z.X) (cc : Ideal (𝓞 H.host.K)) (δ : ℂ) (χ : TaylorLogMetric.IdE H → ℂ) (cD : H.what₂.Tau → ℂ)
    (sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)) (S : Set ℕ) (mu : Tup Z.X.F Z.X.E Z.X.K S)
    (cst : LocCst Z.X (rowSG Z.Pr sel mu)) (u : Z.Pr.Word) : Prop where
  ok : Z.Ok
  ana : GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable.AnaOk Z s cc δ χ cD
  chiK : GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation.ChiInK s χ
  isSel : IsSel Z.X sel
  host : hostS H.host.q H.host.d (Z.Pr.g 0) (Z.Pr.g 1) (Set.range Z.Pr.T) ⊆ S
  small : ∀ l ∈ H.host.small, l ∈ S
  cop : ∀ P ∈ Sall sel mu u, Nat.Coprime (Ideal.absNorm cc) (Ideal.absNorm P.asIdeal)
  cst_ok : cst.Ok
  tied : ∃ (m0 : Fin Z.R.m → Formalism.L2.Host.HChar Z.X.E) (eta : Formalism.L2.Host.HChar Z.X.E),
    Z.Ch.Tied Z.sig0 (fun j τ => (Z.W.row τ).e j) m0 eta ∧ MuqTieG (Pr := Z.Pr) (R := Z.R) sel mu cst Z.sig0 m0
section Position
variable {Pr : Primes X} {u : Pr.Word} {SG : Finset (HeightOneSpectrum (𝓞 X.E))} {n : ℕ}
theorem moveHyp_of_notMem (hPr : Pr.Ok) (h : ∀ w ∈ SG, (Pr.T u : 𝓞 X.E) ∉ w.asIdeal) (P : Pr.vT u) :
    MoveHyp (Pr.vT u) SG P := by
  refine ⟨(moveHyp_of_ok hPr u P).ne, (moveHyp_of_ok hPr u P).st, fun w => ⟨fun e => ?_, fun e => ?_⟩⟩
  · apply h w.1 w.2
    rw [e]
    exact T_mem hPr u P
  · apply h w.1 w.2
    rw [e, mem_conjP, map_natCast]
    exact T_mem hPr u P
end Position
namespace Hyp
variable {Z : Dat} {H : D7} {s : Seam H Z.X} {cc : Ideal (𝓞 H.host.K)} {δ : ℂ} {χ : TaylorLogMetric.IdE H → ℂ} {cD : H.what₂.Tau → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ} {mu : Tup Z.X.F Z.X.E Z.X.K S}
  {cst : LocCst Z.X (rowSG Z.Pr sel mu)} {u : Z.Pr.Word}
end Hyp
example {n : ℕ} (SB : Finset (HeightOneSpectrum (𝓞 X.E))) : Framed (SB := SB) (stdLat X.E n) fun _ => 1 := fun _ _ => Iff.rfl
example (hPr : Pr.Ok) (P : Pr.vT u) : MoveHyp (Pr.vT u) ∅ P ∧ MoveHyp (Pr.vT u) Pr.vGs P :=
  ⟨moveHyp_of_notMem hPr (by simp) P, moveHyp_of_ok hPr u P⟩
example (P : Pr.vT u) : ¬ MoveHyp (Pr.vT u) {P.1} P := fun h => (h.sg ⟨P.1, Finset.mem_singleton_self _⟩).1 rfl
example {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E (R.N i) (Pr.vT u) SG)
    (fr : Frs X.E (R.N i) (rowSG Pr sel mu)) (d' : DecoSet X.E (R.N j) (Pr.vT u) SG') (fr' : Frs X.E (R.N j) (rowSG Pr sel mu)) :
    term W Ch sel mu cst A u i j d fr d' fr' (fun _ => 0) = 0 := by
  simp [term, ker, kerOf, latSum]
end GlobalTheory.KerT


