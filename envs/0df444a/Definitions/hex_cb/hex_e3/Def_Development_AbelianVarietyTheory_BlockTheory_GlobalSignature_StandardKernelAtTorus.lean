-- Prove2me | Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:47:25.818388+00:00
-- url     : https://prove2.me/theorems/cbe3c4f1-b241-50e4-97aa-514b627b81c4
-- title:
--   Standard Kernel At Torus
-- statement:
--   Definitions and structural lemmas for Standard Kernel At Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StandardKernelAtTorus.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.StandardKernelAtTorus
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
section Adjoint
variable {E : Type} [Field E] [StarRing E] {a b : ℕ}
def adj (x : HomE E a b) : HomE E b a where
  toFun w := fun α => ∑ β : Fin b, star (x (Pi.single α 1) β) * w β
  map_add' w w' := by funext α; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := by funext α; simp [Finset.mul_sum, mul_left_comm]
end Adjoint
section Sets
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
def StdAtT {n : ℕ} (d : Deco E n ST SG) : Prop := ∀ P : ST, d.at P.1 = stdAt E n P.1
def suppPts (d : Deco E a ST SG) (d' : Deco E b ST SG') : Set (HomE E a b) :=
  {x | ∀ P : ST, ∀ y ∈ d.at P.1, x y ∈ d'.at P.1 ∧ d'.f P (x y) = d.f P y}
def dualPts (d : Deco E a ST SG) (d' : Deco E b ST SG') : Set (HomE E a b) :=
  {x | ∀ P : ST, ∀ y ∈ d'.at P.1, d'.f P y = 0 → adj x y ∈ d.at P.1}
end Sets
section Table
variable {X : Fields} {a b : ℕ}
def diracMom {p : ℕ} [Fact p.Prime] (ι : X.K →+* ℂ_[p]) (uu : X.Tau → ℂ_[p]) (x : HomE X.E a b)
    (m : DVar X.Tau a b →₀ ℕ) : ℂ_[p] :=
  m.prod fun k n => (uu k.1 * ι (X.emb k.1 (adj x (Pi.single k.2.1 1) k.2.2))) ^ n
def kerTable (A : Amb X) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (cA cB : ℕ)
    (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (Ξ : HomE X.E a b → X.K)
    (m : DVar X.Tau a b →₀ ℕ) : X.K :=
  latSum (divLat cA (homAt Sall N N')) (mulLat cB (homAt Sall N N')) fun x => Ξ x * A.jetK Sall N N' cB x m
def RatAt (A : Amb X) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (cA cB : ℕ)
    (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (Ξ : HomE X.E a b → X.K)
    (m : DVar X.Tau a b →₀ ℕ) : Prop :=
  ∀ x ∈ divLat cA (homAt Sall N N'), Ξ x ≠ 0 →
    ∃ k : X.K, A.σ₀ k = (A.chiF a b N N')⁻¹ * jetC A.cD (A.thInd Sall N N' cB x) m
def InMomClosure {p : ℕ} [Fact p.Prime] {I H : Type} (G : Set I) (t : I → ℂ_[p]) (κ : ℂ_[p]) (Z : Set H) (mom : H → I → ℂ_[p]) : Prop :=
  ∀ M : Finset I, (∀ m ∈ M, m ∈ G) → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (r : Fin n → ℂ_[p]) (z : Fin n → H), (∀ i, ‖r i‖ ≤ 1) ∧ (∀ i, z i ∈ Z) ∧
      ∀ m ∈ M, ‖t m - κ * ∑ i, r i * mom (z i) m‖ < ε
end Table
def Induces {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (ι : K →+* ℂ_[p]) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ k : 𝓞 K, ‖ι (k : K)‖ < 1 ↔ k ∈ w.asIdeal
def OffT {E : Type} [Field E] [NumberField E] [StarRing E] (SB : Finset (HeightOneSpectrum (𝓞 E))) (q₁ c T : ℕ) : Prop :=
  ∀ P ∈ SB, conjPrime₂ P ∉ SB ∧ ((2 : ℕ) : 𝓞 E) ∉ P.asIdeal ∧ (q₁ : 𝓞 E) ∉ P.asIdeal ∧ (c : 𝓞 E) ∉ P.asIdeal ∧ (T : 𝓞 E) ∉ P.asIdeal
def DatumOffT {X : Fields} {a b : ℕ} (SB Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (cA cB' : ℕ)
    (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (w : HeightOneSpectrum (𝓞 X.K))
    (Φ : HomE X.E a b → X.K) : Prop :=
  (∀ x ∈ divLat cA (homAt Sall N N'), ∀ x' ∈ divLat cA (homAt Sall N N'), x - x' ∈ mulLat cB' (homAt SB N N') → Φ x = Φ x') ∧
  ∀ x ∈ divLat cA (homAt Sall N N'), w.valuation X.K (Φ x) ≤ 1
def MomAt {X : Fields} (A : Amb X) (Pr : Primes X) (u : Pr.Word) (good : Finset (HeightOneSpectrum (𝓞 X.E)) → Prop)
    {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (𝓞 X.K)) (ι : X.K →+* ℂ_[p]) (uu : X.Tau → ℂ_[p]) : Prop :=
  ∀ (a b : ℕ), Even a → Even b →
  ∀ (SB Sall : Finset (HeightOneSpectrum (𝓞 X.E))), good SB → (∀ P, P ∈ Sall ↔ P ∈ Pr.vT u ∨ P ∈ SB) →
  ∀ (SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))) (d : DecoSet X.E a (Pr.vT u) SG) (d' : DecoSet X.E b (Pr.vT u) SG'),
    StdAtT d.1 → StdAtT d'.1 →
  ∀ (cA cB' : ℕ), Nat.Coprime cA (Pr.T u) → Nat.Coprime cB' (Pr.T u) →
  ∀ Φ : HomE X.E a b → X.K, DatumOffT SB Sall cA cB' d.1.N d'.1.N w Φ →
    (seenBarC Pr u w →
      InMomClosure {m | RatAt A Sall cA (Pr.T u * cB') d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Φ x) m}
        (fun m => ι (kerTable A Sall cA (Pr.T u * cB') d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Φ x) m))
        1 (suppPts d.1 d'.1) (diracMom ι uu)) ∧
    (seenC Pr u w →
      InMomClosure {m | RatAt A Sall cA (Pr.T u * cB') d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Φ x) m}
        (fun m => ι (kerTable A Sall cA (Pr.T u * cB') d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Φ x) m))
        (((p : ℂ_[p]) ^ (X.f * a))⁻¹) (dualPts d.1 d'.1) (diracMom ι uu))
def MomT : Prop :=
  ∀ (D : D7) (X : Fields) (s : Seam D X), s.Ok → X.Ok →
  ∀ (Pr : Primes X), Pr.Ok → X.IsCond Pr.cond →
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
  ∀ (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ), TaylorLogMetric.IsChi D χ → IsDgen D cD →
  ∀ (u : Pr.Word), Nat.Coprime (Ideal.absNorm cc) (Pr.T u) →
  ∀ (p : ℕ) [Fact p.Prime], p = Pr.T u →
  ∀ (w : HeightOneSpectrum (𝓞 X.K)) (ι : X.K →+* ℂ_[p]), Induces ι w →
    ∃ uu : X.Tau → ℂ_[p], (∀ τ, ‖uu τ‖ = 1) ∧
      MomAt (ambOf s B χ cD) Pr u (fun SB => OffT SB D.host.q (Ideal.absNorm cc) (Pr.T u)) w ι uu
end GlobalTheory.IndefiniteRowSideFullHecke.StandardKernelAtTorus


