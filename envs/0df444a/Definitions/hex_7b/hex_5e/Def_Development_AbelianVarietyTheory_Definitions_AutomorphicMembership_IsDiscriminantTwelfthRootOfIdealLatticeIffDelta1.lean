-- Prove2me | Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:31:44.793465+00:00
-- url     : https://prove2.me/theorems/7b5ee685-013b-545b-b35b-f9d38167094d
-- title:
--   Is Discriminant Twelfth Root Of Ideal Lattice Iff Delta1
-- statement:
--   Definitions and structural lemmas for Is Discriminant Twelfth Root Of Ideal Lattice Iff Delta1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
noncomputable section
namespace GlobalTheory.Mem.Col2.Th
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
variable {R : Ranks} (H : Host R) {ι : Type} [Fintype ι] (emb : ι → H.E →+* ℂ)
abbrev Lt (N : ℕ) : Type := Submodule (𝓞 H.E) (Fin N → H.E)
abbrev VC (ι : Type) (N N' : ℕ) : Type := ι → Fin N' → Fin N → ℂ
def lamOf (cc : Ideal (𝓞 H.K)) (δ : ℂ) : AddSubgroup ℂ :=
  AddSubgroup.closure {w | ∃ c ∈ cc, w = δ * H.φ₀ (((c : H.K) : H.E))}
def IsDiscriminantTwelfthRootOfIdealLattice (cc : Ideal (𝓞 H.K)) (δ : ℂ) : Prop := δ ^ 12 = TaylorLogMetric.discr (lamOf H cc 1)
def IsTwoTorsionPointUnkilled (Λ : AddSubgroup ℂ) (t : ℂ) : Prop :=
  2 * t ∈ Λ ∧ ((1 + Complex.I * (Real.sqrt H.d : ℂ)) / 2) * t ∉ Λ ∧
    ((1 - Complex.I * (Real.sqrt H.d : ℂ)) / 2) * t ∉ Λ
def stdL (N : ℕ) : Lt H N := Submodule.pi Set.univ fun _ => (1 : Submodule (𝓞 H.E) H.E)
def homL {N N' : ℕ} (L : Lt H N) (L' : Lt H N') : Submodule (𝓞 H.E) (Matrix (Fin N') (Fin N) H.E) :=
  Submodule.span (𝓞 H.E) {A | ∀ x ∈ L, A.mulVec x ∈ L'}
def YYl {N N' : ℕ} (L : Lt H N) (L' : Lt H N') : Submodule (𝓞 H.E) (Matrix (Fin N') (Fin N) H.E) :=
  Submodule.span (𝓞 H.E) {B | ∃ a ∈ (H.AA0 : Submodule (𝓞 H.E) H.E), ∃ A ∈ homL H L L', B = a • A}
def La (Λ : AddSubgroup ℂ) {N N' : ℕ} (L : Lt H N) (L' : Lt H N') : AddSubgroup (VC ι N N') :=
  AddSubgroup.closure {z | ∃ w ∈ Λ, ∃ A ∈ YYl H L L', z = w • (fun τ i j => emb τ (A i j) : VC ι N N')}
def Hf (Λ : AddSubgroup ℂ) {N N' : ℕ} (z w : VC ι N N') : ℂ :=
  (∑ τ, ∑ i, ∑ j, z τ i j * (starRingEnd ℂ) (w τ i j)) / (TaylorLogMetric.area Λ : ℂ)
def al (Λ : AddSubgroup ℂ) {N N' : ℕ} (x : VC ι N N') : ℂ :=
  (-1 : ℂ) ^ (round (Real.sqrt H.d / 2 * (Hf Λ x x).re))
def U (Λ : AddSubgroup ℂ) {N N' : ℕ} (x : VC ι N N') (G : VC ι N N' → ℂ) : VC ι N N' → ℂ :=
  fun z => G (z + x) * Complex.exp (-(Real.pi : ℂ) * Hf Λ z x - (Real.pi : ℂ) * Hf Λ x x / 2)
def Iop (Λ : AddSubgroup ℂ) {N N' : ℕ} (La₁ La₂ : AddSubgroup (VC ι N N')) (G : VC ι N N' → ℂ) : VC ι N N' → ℂ :=
  fun z => ((Real.sqrt ((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ : ℂ) *
    ∑ᶠ q : La₂ ⧸ La₁.addSubgroupOf La₂,
      al H Λ ((Quotient.out q : La₂) : VC ι N N') * U Λ ((Quotient.out q : La₂) : VC ι N N') G z
def detId {N : ℕ} (L L' : Lt H N) : Submodule (𝓞 H.E) H.E :=
  Submodule.span (𝓞 H.E) {x | ∃ A : Matrix (Fin N) (Fin N) H.E, (∀ v ∈ L, A.mulVec v ∈ L') ∧ x = A.det}
def lamMM (Λ : AddSubgroup ℂ) : AddSubgroup (ι → ℂ) :=
  AddSubgroup.closure {z | ∃ w ∈ Λ, ∃ a ∈ H.AA0, z = fun τ => w * emb τ a}
def mmM (M : IntermediateField ℚ ℂ) [NumberField M] : Submodule (𝓞 M) (ι → M) :=
  Submodule.span (𝓞 M) {v | ∃ a ∈ (H.AA0 : Submodule (𝓞 H.E) H.E), v = fun τ => TaylorLogMetric.liftM M (emb τ a)}
def ellT (M : IntermediateField ℚ ℂ) [NumberField M] (τ : ι) : Submodule (𝓞 M) M :=
  (mmM H emb M).comap (LinearMap.single (𝓞 M) (fun _ : ι => (M : Type)) τ)
def IsDgen (cD : ι → ℂ) : Prop :=
  ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M), (∀ τ x, emb τ x ∈ M) ∧ ∀ τ, ∃ s : M, (s : ℂ) = cD τ ∧
    ellT H emb M τ = Submodule.span (𝓞 M) {s}
def SplitK (p : ℕ) : Prop := p = 2 ∨ jacobiSym (-(H.d : ℤ)) p = 1
variable (ι) in

abbrev IsoK : Type := IsoKG H.K H.E H.conj ι
variable {H} in

def AtP (γ : IsoK H ι) (p : ℕ) : Prop :=
  (∀ x : Fin 4 → H.E, (∀ a, x a ∈ H.AA0) → ∃ s : ℕ, Nat.Coprime s p ∧
    ∀ w, (s : H.K) * γ.g x w ∈ (algebraMap (𝓞 H.K) H.K).range) ∧
  ∀ v : Fin 4 × ι → H.K, (∀ w, v w ∈ (algebraMap (𝓞 H.K) H.K).range) →
    ∃ s : ℕ, Nat.Coprime s p ∧ ∀ a, (s : H.E) * γ.g.symm v a ∈ H.AA0
variable {H} in

def detRel (γ γ₀ : IsoK H ι) : H.K :=
  LinearMap.det ((γ₀.g.symm.trans γ.g : (Fin 4 × ι → H.K) ≃ₗ[H.K] _) : (Fin 4 × ι → H.K) →ₗ[H.K] (Fin 4 × ι → H.K))
variable {H} in

structure KapIn (γ₀ : IsoK H ι) where
  pp : ℕ → IsDedekindDomain.HeightOneSpectrum (𝓞 H.K)
  pp_over : ∀ p, p.Prime → SplitK H p → ((p : ℕ) : 𝓞 H.K) ∈ (pp p).asIdeal
  pi : ℕ → 𝓞 H.K
  pi_gen : ∀ p, p.Prime → SplitK H p → (pp p).asIdeal ^ classNumber H.K = Ideal.span {pi p}
  gaP : ℕ → IsoK H ι
  gaP_at : ∀ p, p.Prime → SplitK H p → AtP (gaP p) p
  rt : ℕ → ℂ
  rt_pow : ∀ p, p.Prime → SplitK H p → rt p ^ (2 * classNumber H.K)
    = H.φ₀ (((pi p : 𝓞 H.K) : H.K) : H.E) / H.φ₀ (H.conj (((pi p : 𝓞 H.K) : H.K) : H.E))
variable {H} in

def KapIn.yP {γ₀ : IsoK H ι} (k : KapIn γ₀) (p : ℕ) : ℤ :=
  -WithZero.log ((k.pp p).valuation H.K (detRel (k.gaP p) γ₀))
variable {H} in

def KapIn.kappa {γ₀ : IsoK H ι} (k : KapIn γ₀) : ℂ :=
  ∏ᶠ p : {p : ℕ // p.Prime ∧ SplitK H p}, k.rt p ^ (-(k.yP p))
structure VacIn (cc : Ideal (𝓞 H.K)) (δ : ℂ) where
  L : PeriodPair
  lat : L.lattice.toAddSubgroup = lamOf H cc δ
  ω₀ : ℂ
  t0 : IsTwoTorsionPointUnkilled H (lamOf H cc δ) (ω₀ / 2)
  γ₀ : IsoK H ι
  gC : (Fin 4 × ι → ℂ) ≃ₗ[ℂ] (Fin 4 × ι → ℂ)
  gC_spec : ∀ x : Fin 4 → H.E, gC (fun w => emb w.2 (x w.1)) = fun w => H.φ₀ ((γ₀.g x w : H.K) : H.E)
  kc : KapIn γ₀
def chiFac (χ : Submodule (𝓞 H.E) H.E → ℂ) (N N' : ℕ) (L : Lt H N) (L' : Lt H N') : ℂ :=
  χ (detId H (stdL H N) L) ^ (((N' / 2 : ℕ) : ℤ)) * χ (detId H (stdL H N') L') ^ (-((N / 2 : ℕ) : ℤ))
def perAA (cc : Ideal (𝓞 H.K)) : Submodule (𝓞 H.E) H.E :=
  Submodule.span (𝓞 H.E) {r | ∃ c ∈ cc, ∃ t ∈ H.AA0, r = (((c : 𝓞 H.K) : H.K) : H.E) * t}
namespace VacIn
variable {H emb} {cc : Ideal (𝓞 H.K)} {δ : ℂ} (V : VacIn H emb cc δ)
def thMM : (ι → ℂ) → ℂ := thM V.L V.ω₀ (Real.sqrt H.d / 2) (lamMM H emb (lamOf H cc δ)) V.gC V.kc.kappa
def thZero (N N' : ℕ) : VC ι N N' → ℂ := tensPow V.thMM N N'
def thHalf (N N' : ℕ) (L : Lt H N) : VC ι N N' → ℂ :=
  Iop H (lamOf H cc δ) (La H emb (lamOf H cc δ) (stdL H N) (stdL H N')) (La H emb (lamOf H cc δ) L (stdL H N')) (V.thZero N N')
def thMoved (N N' : ℕ) (L : Lt H N) (L' : Lt H N') : VC ι N N' → ℂ :=
  Iop H (lamOf H cc δ) (La H emb (lamOf H cc δ) L (stdL H N')) (La H emb (lamOf H cc δ) L L') (V.thHalf N N' L)
def eNat (χ : Submodule (𝓞 H.E) H.E → ℂ) (N N' : ℕ) (L : Lt H N) (L' : Lt H N') : VC ι N N' → ℂ :=
  fun z => chiFac H χ N N' L L' * V.thMoved N N' L L' z
end VacIn
section Record
variable (D : D7)
variable {D} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
def KapIn.toRec {γ₀ : IsoK D.host D.what₂.Tau} (k : KapIn γ₀) : KapChoice (D := D) γ₀ :=
  ⟨k.pp, k.pp_over, k.pi, k.pi_gen, k.gaP, k.gaP_at, k.rt, k.rt_pow⟩
def KapIn.ofRec {γ₀ : IsoK D.host D.what₂.Tau} (k : KapChoice (D := D) γ₀) : KapIn γ₀ :=
  ⟨k.pp, k.pp_over, k.pi, k.pi_gen, k.gaP, k.gaP_at, k.rt, k.rt_pow⟩
def VacIn.toRec (V : VacIn D.host (TaylorLogMetric.embT D) cc δ) : Formalism.L2.Ker.Base D cc δ :=
  ⟨V.L, V.lat, V.ω₀, V.t0, V.γ₀, V.gC, V.gC_spec, V.kc.toRec⟩
def VacIn.ofRec (B : Formalism.L2.Ker.Base D cc δ) : VacIn D.host (TaylorLogMetric.embT D) cc δ :=
  ⟨B.L, B.lat, B.ω₀, B.t0, B.γ₀, B.gC, B.gC_spec, KapIn.ofRec B.kc⟩
end Record
example (Λ : AddSubgroup ℂ) {N N' : ℕ} (c : ℂ) (z w : VC ι N N') : Hf Λ (c • z) w = c * Hf Λ z w := by
  simp only [Hf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
example (Λ : AddSubgroup ℂ) {N N' : ℕ} (G : VC ι N N' → ℂ) : Iop H Λ ⊥ ⊥ G = G := by
  funext z
  have h0 : ∀ q : (⊥ : AddSubgroup (VC ι N N')) ⧸ (⊥ : AddSubgroup (VC ι N N')).addSubgroupOf ⊥,
      ((Quotient.out q : (⊥ : AddSubgroup (VC ι N N'))) : VC ι N N') = 0 := fun q => AddSubgroup.mem_bot.1 (Quotient.out q).2
  have hU : Unique ((⊥ : AddSubgroup (VC ι N N')) ⧸ (⊥ : AddSubgroup (VC ι N N')).addSubgroupOf ⊥) :=
    ⟨⟨QuotientAddGroup.mk 0⟩, fun q => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [Subsingleton.elim x 0]
      rfl⟩
  simp only [Iop, h0, finsum_unique]
  simp [al, U, Hf]
end GlobalTheory.Mem.Col2.Th
end


