-- Prove2me | Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:25:17.305938+00:00
-- url     : https://prove2.me/theorems/24266da9-1104-5dd1-926b-b9049653f34f
-- title:
--   Jet Sum Table
-- statement:
--   Definitions and structural lemmas for Jet Sum Table, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/JetSumTable.lean

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
section Supp
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
def adj (x : HomE E a b) : HomE E b a := Matrix.toLin' (LinearMap.toMatrix' x).conjTranspose
variable {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
def suppBar (d : Deco E a ST SG) (d' : Deco E b ST SG') : Set (HomE E a b) :=
  {x | ∀ P : ST, ∀ y ∈ d.at P.1, x y ∈ d'.at P.1 ∧ d'.f P (x y) = d.f P y}
def suppP (d : Deco E a ST SG) (d' : Deco E b ST SG') : Set (HomE E a b) :=
  {x | ∀ P : ST, ∀ y ∈ d'.at P.1, d'.f P y = 0 → adj x y ∈ d.at P.1}
def StdAtT {n : ℕ} (d : Deco E n ST SG) : Prop := ∀ P : ST, d.at P.1 = stdAt E n P.1
end Supp
section Mom
variable {p : ℕ} [Fact p.Prime]
def InIntClosure {H I : Type} (Sup : Set H) (tab : H → I → ℂ_[p]) (M : Set I) (J : I → ℂ_[p]) : Prop :=
  ∀ F : Finset I, (F : Set I) ⊆ M → ∀ ε : ℝ, 0 < ε →
    ∃ c : H →₀ ℂ_[p], (c.support : Set H) ⊆ Sup ∧ (∀ x, ‖c x‖ ≤ 1) ∧
      ∀ m ∈ F, ‖J m - c.sum fun x r => r * tab x m‖ < ε
theorem InIntClosure.single {H I : Type} {Sup : Set H} (tab : H → I → ℂ_[p]) (M : Set I) {x : H} (hx : x ∈ Sup) :
    InIntClosure Sup tab M (tab x) := by
  classical
  intro F _ ε hε
  refine ⟨Finsupp.single x 1, ?_, ?_, ?_⟩
  · intro y hy
    have := Finsupp.support_single_subset (Finset.mem_coe.1 hy)
    rw [Finset.mem_singleton] at this
    exact this ▸ hx
  · intro y
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  · intro m _
    simp [hε]
variable {X : Fields} {a b : ℕ}
def Induces (ι : X.K →+* ℂ_[p]) (w : HeightOneSpectrum (𝓞 X.K)) : Prop :=
  ∀ y : 𝓞 X.K, y ∈ w.asIdeal ↔ ‖ι (y : X.K)‖ < 1
def ptTab (ι : X.K →+* ℂ_[p]) (u : X.Tau → ℂ_[p]) (x : HomE X.E a b) (m : DVar X.Tau a b →₀ ℕ) : ℂ_[p] :=
  m.prod fun k n => (u k.1 * ι (X.emb k.1 (adj x (Pi.single k.2.1 1) k.2.2))) ^ n
end Mom
section Tab
variable {X : Fields} (A : Amb X) {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 X.E))) (cA cB : ℕ)
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (Ξ : HomE X.E a b → X.K)
def jetSum (m : DVar X.Tau a b →₀ ℕ) : X.K :=
  latSum (divLat cA (homAt S N N')) (mulLat cB (homAt S N N')) fun x => Ξ x * A.jetK S N N' cB x m
def RatIdx : Set (DVar X.Tau a b →₀ ℕ) :=
  {m | ∀ x ∈ divLat cA (homAt S N N'), Ξ x ≠ 0 →
    ∃ k : X.K, A.σ₀ k = (A.chiF a b N N')⁻¹ * jetC A.cD (A.thInd S N N' cB x) m}
def OffDatum (SB : Finset (HeightOneSpectrum (𝓞 X.E))) (w : HeightOneSpectrum (𝓞 X.K)) (Ξ₀ : HomE X.E a b → X.K) : Prop :=
  ∀ x ∈ divLat cA (homAt SB N N'),
    w.valuation X.K (Ξ₀ x) ≤ 1 ∧ ∀ y ∈ mulLat cB (homAt SB N N'), Ξ₀ (x + y) = Ξ₀ x
end Tab
def AnaOk (D : Dat) {H : D7} (s : Seam H D.X) (cc : Ideal (𝓞 H.host.K)) (δ : ℂ) (χ : TaylorLogMetric.IdE H → ℂ)
    (cD : H.what₂.Tau → ℂ) : Prop :=
  s.Ok ∧ s.σ₀ = D.sig0 ∧ TaylorLogMetric.IsCurveIdeal H cc ∧ TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice H cc δ ∧ TaylorLogMetric.IsChi H χ ∧ IsDgen H cD
def MomAt (D : Dat) {H : D7} (cc : Ideal (𝓞 H.host.K)) (A : Amb D.X) (u : D.Pr.Word) [Fact (D.Pr.T u).Prime]
    (w : HeightOneSpectrum (𝓞 D.X.K)) (ι : D.X.K →+* ℂ_[D.Pr.T u]) (un : D.X.Tau → ℂ_[D.Pr.T u]) : Prop :=
  ∀ (sel : HeightOneSpectrum (𝓞 D.X.F) → HeightOneSpectrum (𝓞 D.X.E)) (S : Set ℕ) (mu : Tup D.X.F D.X.E D.X.K S)
    (cst : LocCst D.X (rowSG D.Pr sel mu)),
    IsSel D.X sel → hostS H.host.q H.host.d (D.Pr.g 0) (D.Pr.g 1) (Set.range D.Pr.T) ⊆ S →
    (∀ P ∈ rowSG D.Pr sel mu, Nat.Coprime (Ideal.absNorm cc) (qOf P)) →
    ∀ (i b : ℕ), i < D.R.m → b = D.R.N (i + 1) →
    ∀ (SG SG' : Finset (HeightOneSpectrum (𝓞 D.X.E)))
      (d : DecoSet D.X.E (D.R.N i) (D.Pr.vT u) SG) (d' : DecoSet D.X.E b (D.Pr.vT u) SG'),
      StdAtT d.1 → StdAtT d'.1 →
      ∀ Ξ₀ : HomE D.X.E (D.R.N i) b → D.X.K,
        OffDatum (cAof sel mu cst) (cBof sel mu cst u) d.1.N d'.1.N (rowSG D.Pr sel mu) w Ξ₀ →
        (seenBarC D.Pr u w →
          InIntClosure (suppBar d.1 d'.1) (ptTab ι un)
            (RatIdx A (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) d.1.N d'.1.N fun x => phiT D.X.K d.1 d'.1 x * Ξ₀ x)
            fun m => ι (jetSum A (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) d.1.N d'.1.N
              (fun x => phiT D.X.K d.1 d'.1 x * Ξ₀ x) m)) ∧
        (seenC D.Pr u w →
          InIntClosure (suppP d.1 d'.1)
            (fun x m => ((D.Pr.T u : ℂ_[D.Pr.T u]) ^ (D.X.f * D.R.N i))⁻¹ * ptTab ι un x m)
            (RatIdx A (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) d.1.N d'.1.N fun x => phiT D.X.K d.1 d'.1 x * Ξ₀ x)
            fun m => ι (jetSum A (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) d.1.N d'.1.N
              (fun x => phiT D.X.K d.1 d'.1 x * Ξ₀ x) m))
def JetMoments : Prop :=
  ∀ (D : Dat), D.Ok →
  ∀ (H : D7) (s : Seam H D.X) (cc : Ideal (𝓞 H.host.K)) (δ : ℂ) (B : Base H cc δ) (χ : TaylorLogMetric.IdE H → ℂ) (cD : H.what₂.Tau → ℂ),
    AnaOk D s cc δ χ cD →
    ∀ (u : D.Pr.Word) [Fact (D.Pr.T u).Prime], Nat.Coprime (Ideal.absNorm cc) (D.Pr.T u) →
    ∀ (w : HeightOneSpectrum (𝓞 D.X.K)) (ι : D.X.K →+* ℂ_[D.Pr.T u]), Induces ι w →
      ∃ un : D.X.Tau → ℂ_[D.Pr.T u], (∀ τ, ‖un τ‖ = 1) ∧ MomAt D cc (ambOf s B χ cD) u w ι un
end GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable


