-- Prove2me | Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
-- name    : Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:17:41.057392+00:00
-- url     : https://prove2.me/theorems/86dc7db7-981f-5c67-8231-eb245d7545de
-- title:
--   Is Ep Cont
-- statement:
--   Definitions and structural lemmas for Is Ep Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinContinuation/IsEpCont.lean

import Definitions.hex_e3.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_ConvGrOf
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
namespace PositivityTheory.RgEis
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection GroundTheory.Automorphic.Reduction
variable (k : Type) [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
def intAd : Subring 𝔸[k] := ⨅ v : HeightOneSpectrum (𝓞 k), (v.adicCompletionIntegers k).toSubring.comap (finEval v)
def adStd : Ad k 𝔸[k] where
  i := algebraMap k 𝔸[k]
  σ := RingHom.id _
  O := intAd k
  W := InfinitePlace k
  φ w := (InfinitePlace.Completion.extensionEmbedding w).comp (infEval w)
  lg x := Real.log (IdeleGroup.ideleModule k x : ℝ)
  χ := 1
variable {k}
def lineZeta (Ψ : (ι → 𝔸[k]) → ℂ) (ω : HeckeCharacter k) (z : ℂ) (x : ι → 𝔸[k]) : ℂ :=
  globalZeta (fun t => Ψ (t • x)) ω z
def ratV (ξ : ι → k) : ι → 𝔸[k] := fun i => algebraMap k 𝔸[k] (ξ i)
def epstein (Ψ : (ι → 𝔸[k]) → ℂ) (ω : HeckeCharacter k) (z : ℂ) (m : GL ι 𝔸[k]) : ℂ :=
  ∑' l : Projectivization k (ι → k), lineZeta Ψ ω z (((m⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ ratV l.rep)
def tInv {R : Type} [CommRing R] : GL ι R →* GL ι R where
  toFun g := ⟨((g⁻¹ : GL ι R) : Matrix ι ι R)ᵀ, (g : Matrix ι ι R)ᵀ,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp [Matrix.transpose_mul]
structure IsEpCont (Ψ : (ι → 𝔸[k]) → ℂ) (ω : HeckeCharacter k) (F : ℂ → GL ι 𝔸[k] → ℂ) : Prop where
  entire : ∀ m, Differentiable ℂ (F · m)
  cont : Continuous fun y : ℂ × GL ι 𝔸[k] => F y.1 y.2
  eq : ∀ z : ℂ, (Fintype.card ι : ℝ) < z.re → ∀ m, F z m = z * (z - Fintype.card ι) * epstein Ψ ω z m
  strip : ∀ (a b : ℝ) (C : Set (GL ι 𝔸[k])), IsCompact C → ∃ M : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ∀ m ∈ C,
    ‖F z m‖ ≤ M * (1 + ‖z‖) ^ 2
def StdGood : Prop := ∀ (k : Type) [Field k] [NumberField k], (adStd k).GoodL
def EpConv : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (ι : Type) [Fintype ι] [DecidableEq ι] (Ψ : (ι → 𝔸[k]) → ℂ),
    Ψ ∈ GJMatrix.schwartzBruhatPi k ι →
    (∀ (i₀ : ι) (a b : ℝ) (C : Set (GL ι 𝔸[k])), 1 < a → IsCompact C → ∃ f : IdeleGroup k → ℝ,
      Integrable f (ideleMeasure k) ∧ ∀ x : ℝ, a ≤ x → x ≤ b → ∀ m ∈ C, ∀ t : IdeleGroup k,
        ‖Ψ ((t : 𝔸[k]) • ((m : Matrix ι ι 𝔸[k]) *ᵥ Pi.single i₀ 1))‖ * (IdeleGroup.ideleModule k t : ℝ) ^ x ≤ f t) ∧
    ∀ (x : ℝ) (C : Set (GL ι 𝔸[k])), max 1 (Fintype.card ι : ℝ) < x → IsCompact C →
      ∃ u : Projectivization k (ι → k) → ℝ, Summable u ∧ ∀ m ∈ C, ∀ l,
        ∫ t : IdeleGroup k, ‖Ψ ((t : 𝔸[k]) • ((m : Matrix ι ι 𝔸[k]) *ᵥ ratV l.rep))‖ *
          (IdeleGroup.ideleModule k t : ℝ) ^ x ∂ideleMeasure k ≤ u l
def EpMain : Prop :=
  ∀ (k : Type) [Field k] [NumberField k], ∃ V : ℝ, 0 < V ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Ψ : (ι → 𝔸[k]) → ℂ) (ω : HeckeCharacter k), Ψ ∈ GJMatrix.schwartzBruhatPi k ι → ω * ω = 1 →
    ∃ F F' : ℂ → GL ι 𝔸[k] → ℂ, IsEpCont Ψ ω F ∧ IsEpCont (GJMatrix.adelicFourierPi k Ψ) ω F' ∧
      (∀ z m, F z m = modPow (Matrix.GeneralLinearGroup.det m) 1 * F' (Fintype.card ι - z) (tInv m)) ∧
      (ω = 1 → ∀ m, F 0 m = Fintype.card ι * V * Ψ 0 ∧ F (Fintype.card ι) m =
        Fintype.card ι * V * modPow (Matrix.GeneralLinearGroup.det m) 1 * GJMatrix.adelicFourierPi k Ψ 0)
def TestFun : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (ω : HeckeCharacter k), ω * ω = 1 →
    ∀ U ∈ 𝓝 (1 : (adStd k).kGL ι), ∃ (Ψ : (ι → 𝔸[k]) → ℂ) (Ψ₁ : (Unit → 𝔸[k]) → ℂ) (ψ : (adStd k).kGL ι → ℂ),
      Ψ ∈ GJMatrix.schwartzBruhatPi k ι ∧ Ψ₁ ∈ GJMatrix.schwartzBruhatPi k Unit ∧ Continuous ψ ∧ ψ 1 = 1 ∧
      (∀ (t : 𝔸[k]) (κ : (adStd k).kGL ι),
        Ψ (t • (((κ.1⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ Pi.single i₀ 1)) = Ψ₁ (fun _ => t) * ψ κ) ∧
      (∀ κ, ψ κ ≠ 0 → ∃ p : (adStd k).kGL ι, p.1 ∈ stab 𝔸[k] {i₀} ∧ ∃ u ∈ U, κ = p * u ∧
        ψ κ = ω.toIdele (bdet {i₀} p.1) * (‖ψ κ‖ : ℂ)) ∧
      (∀ p κ : (adStd k).kGL ι, p.1 ∈ stab 𝔸[k] {i₀} → ψ (p * κ) = ω.toIdele (bdet {i₀} p.1) * ψ κ) ∧
      (∃ z : ℂ, (Fintype.card ι : ℝ) + 1 < z.re ∧ globalZeta (fun t => Ψ₁ fun _ => t) ω z ≠ 0) ∧
      (ω = 1 → ∀ x : ℝ, 1 < x → globalZeta (fun t => Ψ₁ fun _ => t) ω x ≠ 0)
def TestSph : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι),
    ∃ (Ψ : (ι → 𝔸[k]) → ℂ) (Ψ₁ : (Unit → 𝔸[k]) → ℂ), Ψ ∈ GJMatrix.schwartzBruhatPi k ι ∧
      Ψ₁ ∈ GJMatrix.schwartzBruhatPi k Unit ∧ Ψ 0 = 1 ∧
      (∀ (t : 𝔸[k]) (κ : (adStd k).kGL ι),
        Ψ (t • (((κ.1⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ Pi.single i₀ 1)) = Ψ₁ fun _ => t) ∧
      ∀ x : ℝ, 1 < x → globalZeta (fun t => Ψ₁ fun _ => t) 1 x ≠ 0
structure MirData {G : Type} [Group G] [TopologicalSpace G] (π : G →* GL ι 𝔸[k]) (Γ K : Subgroup G) (i₀ i₁ : ι)
    (ω : HeckeCharacter k) (d : ι → IdeleGroup k) (c : G → ℂ) (η η' l : G → ℝ) : Prop where
  two : 2 ≤ Fintype.card ι
  sq : ω * ω = 1
  cont : Continuous π
  cpt : IsCompact (K : Set G)
  piK : ∀ κ ∈ K, ∃ κ' ∈ (adStd k).kGL ι, (π κ : Matrix ι ι 𝔸[k]) * Matrix.diagonal (fun i => (d i : 𝔸[k])) =
    Matrix.diagonal (fun i => (d i : 𝔸[k])) * (κ' : Matrix ι ι 𝔸[k])
  piΓ : ∀ γ ∈ Γ, π γ ∈ (adStd k).ratGL ι
  trans : ∀ (s : Set ι), s = {i₀} ∨ s = {i₁}ᶜ → ∀ g ∈ (adStd k).ratGL ι, ∃ γ ∈ Γ, g * (π γ)⁻¹ ∈ stab 𝔸[k] s
  par : IsPar Γ K ((stab 𝔸[k] {i₀}).comap π) c
  par' : IsPar Γ K ((stab 𝔸[k] {i₁}ᶜ).comap π) c
  ht : IsHt Γ K ((stab 𝔸[k] {i₀}).comap π) η
  ht' : IsHt Γ K ((stab 𝔸[k] {i₁}ᶜ).comap π) η'
  htl : IsHt Γ K ⊤ l
  val : ∀ p, π p ∈ stab 𝔸[k] {i₀} → c p = ω.toIdele (bdet {i₀} (π p)) ∧ η p = (adStd k).lg (bdet {i₀} (π p))
  val' : ∀ p, π p ∈ stab 𝔸[k] {i₁}ᶜ → c p = ω.toIdele (bdet {i₁} (π p)) ∧ η' p = -(adStd k).lg (bdet {i₁} (π p))
  vall : ∀ g, l g = (adStd k).lg (Matrix.GeneralLinearGroup.det (π g))
def MirGen : Prop := ForRep fun {G} _ _ {_W} _ _ K ρ => ∀ (k : Type) [Field k] [NumberField k] (ι : Type) [Fintype ι]
  [DecidableEq ι] (π : G →* GL ι 𝔸[k]) (Γ : Subgroup G) (i₀ i₁ : ι) (ω : HeckeCharacter k) (d : ι → IdeleGroup k)
  (c : G → ℂ) (η η' l : G → ℝ), SecondCountableTopology G → MirData π Γ K i₀ i₁ ω d c η η' l →
  HasWall Γ K ((stab 𝔸[k] {i₀}).comap π) ((stab 𝔸[k] {i₁}ᶜ).comap π) c η η' (fun g => l g + (Fintype.card ι : ℝ) * η' g) ρ ∧
  (ω = 1 → c = 1 →
    HasFirst Γ K ⊤ ((stab 𝔸[k] {i₀}).comap π) ((stab 𝔸[k] {i₁}ᶜ).comap π) c η η'
      (fun g => l g + (Fintype.card ι : ℝ) * η' g) ρ ∧
    HasLast Γ K ⊤ ((stab 𝔸[k] {i₀}).comap π) ((stab 𝔸[k] {i₁}ᶜ).comap π) c η η'
      (fun g => l g + (Fintype.card ι : ℝ) * η' g) l (Fintype.card ι) ρ)
end PositivityTheory.RgEis


