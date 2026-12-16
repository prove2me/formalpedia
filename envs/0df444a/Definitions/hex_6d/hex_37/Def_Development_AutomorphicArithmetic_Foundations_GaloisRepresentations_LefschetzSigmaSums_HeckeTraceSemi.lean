-- Prove2me | Definitions.hex_6d.hex_37.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HeckeTraceSemi
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HeckeTraceSemi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:12.535486+00:00
-- url     : https://prove2.me/theorems/6d37ee46-11af-5ad1-bc0f-b4cf7ff3bd37
-- title:
--   Hecke Trace Semi
-- statement:
--   Definitions and structural lemmas for Hecke Trace Semi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/HeckeTraceSemi.lean

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_98.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_InvPol
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
import Definitions.hex_28.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_RootSumWOff
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_8a.hex_1c.Thm_GlobalTheory_PolFan_IsFine_sum
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_2e.hex_12.Thm_UpperTheory_Gal_CertificateRingHomMap_Cert_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix NumberField Polynomial GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCx GlobalTheory.LKDef GlobalTheory.RootSumWeights GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open UpperTheory.Gal.W2 (rts locW lefTerm)
open UpperTheory.Gal.CertificateRingHomMap (wop wmul wmap)
open scoped TensorProduct Classical
namespace UpperTheory.Gal.LocalSmoothExtension
def wordFn {H J : Type} [Group H] (K : Subgroup H) (ψ : J → H → ℂ) (w : List J) (f : H → ℂ) : H → ℂ :=
  w.foldr (fun j g => Formalism.UG.conv K (ψ j) g) f
def polyFn {H J : Type} [Group H] (K : Subgroup H) (ψ : J → H → ℂ) (s : List J →₀ ℂ) (f : H → ℂ) : H → ℂ :=
  s.sum fun w c => c • wordFn K ψ w f
def Spec {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : GlobalTheory.LKGeo.Link D G) (lam : (D.F →+* ℂ) → Fin G.n → ℕ)
    (K : Subgroup G.GAf) {J : Type} (ψ : J → G.GAf → ℂ) (θ : J → ℂ) (f : G.GAf → ℂ) : Prop :=
  (∀ j j' w, wordFn K ψ (j :: j' :: w) f = wordFn K ψ (j' :: j :: w) f) ∧
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V) (ξ : Representation ℂ (G.Cˣ × ℚˣ) V),
    IsWt L lam ξ ∧ ∀ s : List J →₀ ℂ, wop θ s ≠ 0 → ∃ a : List J →₀ ℂ,
      Good G K (polyFn K ψ (wmul a s) f) ∧ dTrace G ξ K (polyFn K ψ (wmul a s) f) (Kp G) (oneP G) ≠ 0
def summ {p : ℕ} [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (c : G.F[X] → ℂ → ℂ) (K : Subgroup G.GAf)
    (f : G.GAf → ℂ) (z : Σ q : FCls G, PtsOf G v K q × grp G (Quot.out q).β) : ℂ :=
  ((Nat.card (Stab G v (Quot.out z.1).β (Quot.out z.1).trivAf.choose (Quot.out z.1).trivAf.choose_spec.choose
      (Quot.out z.1).trivAf.choose_spec.choose_spec K (Kp G) (Quot.out z.2.1)) : ℕ) : ℂ)⁻¹ *
    if FixL G v (Quot.out z.1).β z.2.2 (Quot.out z.2.1).2.1 then
      f ((Quot.out z.2.1).1.1⁻¹ * toAfF G (Quot.out z.1).β (Quot.out z.1).trivAf.choose
          (Quot.out z.1).trivAf.choose_spec.choose (Quot.out z.1).trivAf.choose_spec.choose_spec z.2.2 *
          (Quot.out z.2.1).1.1) *
        oneP G ((Quot.out z.2.1).1.2⁻¹ * toP1 G (Quot.out z.1).β z.2.2 * (Quot.out z.2.1).1.2) *
        c (minpoly G.F (((z.2.2 : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) (eigL G v (Quot.out z.1).β z.2.2 (Quot.out z.2.1).2.1)
    else 0
def InvRoots : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]), P.coeff 0 ≠ 0 → ∀ τ : F →+* ℂ,
    rts (invPol P) τ = (rts P τ).map fun z => z⁻¹
def InvPolProps : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]), P.coeff 0 ≠ 0 →
    (invPol P).natDegree = P.natDegree ∧ (invPol P).coeff 0 ≠ 0 ∧ (P.Separable → (invPol P).Separable)
def ListsEx : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (χ : F[X]), χ.natDegree = n → ∃ g : (F →+* ℂ) → Fin n → ℂ, Lists χ g
def SchWEq : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (lam : (F →+* ℂ) → Fin n → ℕ) (χ : F[X]) (g : (F →+* ℂ) → Fin n → ℂ),
    Lists χ g → schW lam χ = ∏ τ, UpperTheory.Gal.Schur.sch (lam τ) (g τ)
def RootW : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t₀ : F →+* ℂ) (ε : (F →+* ℂ) → ℕ) (lam : (F →+* ℂ) → Fin n → ℕ)
    (h : Fin n → ℕ), ComplexEmbedding.conjugate t₀ ≠ t₀ → IsHExp t₀ ε lam h →
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ c : (Fin k → 𝓞 F) →₀ ℂ, (∀ α ∈ c.support, ∀ s, α s ≠ 0 ∧ (2 : 𝓞 F) ∣ α s) ∧
      ∀ χ : F[X], χ.natDegree = n → χ.Separable → χ.coeff 0 ≠ 0 →
        (∃ q : ℝ, ∀ z ∈ rts χ t₀, z * (starRingEnd ℂ) z = q) → ∀ y : ℂ,
        (c.sum fun α w => w * ((rts χ t₀).map fun mu => locW t₀ ε α y χ mu).sum) = schW lam χ * ∑ i, y ^ h i
def HExpInj : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t₀ : F →+* ℂ) (ε : (F →+* ℂ) → ℕ) (lam : (F →+* ℂ) → Fin n → ℕ)
    (h : Fin n → ℕ), (∀ τ, Antitone (lam τ)) → IsHExp t₀ ε lam h → Function.Injective h
def UnifBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (I : Type) [Finite I] (t : I → (F →+* ℂ)) (ε : (F →+* ℂ) → ℕ)
    (lam : (F →+* ℂ) → Fin n → ℕ) (κ : ((F →+* ℂ) → Fin n → ℕ) → I → (Fin n → ℕ) → ℕ),
    ∃ k₀, ∀ (σ : ℂ ≃+* ℂ) (i : I) (h : Fin n → ℕ), IsHExp (t i) ε (conjWt σ lam) h → κ (conjWt σ lam) i h ≤ k₀
def LefSum : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (y : ℂ),
    ∑ a ∈ Finset.range (d + 1), (-y) ^ a * ((Matrix.det (1 + (X : ℂ[X]) • A.map C)).coeff a / (1 - A).det) = lefTerm A y
def CoeffOcc : Prop :=
  ∀ (d n : ℕ) (t : ℕ → ℂ) (c : ℂ) (h : Fin n → ℕ), Function.Injective h → c ≠ 0 →
    (∀ y : ℂ, ∑ a ∈ Finset.range (d + 1), (-y) ^ a * t a = c * ∑ i, y ^ h i) → ∀ i, t (h i) ≠ 0
def EigOf : Prop :=
  ∀ (B J : Type) [Finite B] (W : B → Type) [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)] [∀ b, FiniteDimensional ℂ (W b)]
    (T : ∀ b, J → Module.End ℂ (W b)) (u : ∀ b, Module.End ℂ (W b)) (θ : J → ℂ),
    (∀ b j j' (w : List J), T b j * T b j' * (w.map (T b)).prod * u b = T b j' * T b j * (w.map (T b)).prod * u b) →
    ∃ s : List J →₀ ℂ, wop θ s = 1 ∧ ∀ b, wop (T b) s * u b ≠ 0 → ∃ x : W b, x ≠ 0 ∧ ∀ j, T b j x = θ j • x
def MarkRoots : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : GlobalTheory.LKGeo.Link D G), D.a = 1 → ∀ (i₀ : Fin D.a)
    (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → InvRoots → ∀ P : G.F[X], P.coeff 0 ≠ 0 →
      ((P.map v.embedding).roots).map (markOf L v) = rts (endPol L P) (D.tau i₀)
def DPairPol : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : DPair G) (v : InfinitePlace G.F),
    P.pol.coeff 0 ≠ 0 ∧ ∃ q : ℝ, ∀ z ∈ (P.pol.map v.embedding).roots, z * (starRingEnd ℂ) z = q
def DSumCongr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (wt wt' : G.F[X] → ℂ) (s : ℂ), (∀ P : DPair G, wt P.pol = wt' P.pol * s) →
    ∀ (K : Subgroup G.GAf) (f : G.GAf → ℂ) (r : ℕ) (K' : Subgroup (Gr G r)) (φ : Gr G r → ℂ),
      dSumIrr G wt K f r K' φ = dSumIrr G wt' K f r K' φ * s
def CxFlat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (c : G.F[X] → ℂ → ℂ) (K : Subgroup G.GAf) (f : G.GAf → ℂ)
    (S : Finset (Σ q : FCls G, PtsOf G v K q × grp G (Quot.out q).β)), (∀ z, Seen G v K f z.1 z.2.1 z.2.2 → z ∈ S) →
      cxTotalM G v c K f (Kp G) (oneP G) = ∑ z ∈ S, summ G v c K f z
def CxLin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F) (K : Subgroup G.GAf) (m : ℕ) (f : Fin m → G.GAf → ℂ)
    (a : Fin m → ℂ), (∀ i, CxFin G v K (f i)) → ∀ (A : Type) (w : A →₀ ℂ) (c : A → G.F[X] → ℂ → ℂ),
      cxTotalM G v (fun P μ => w.sum fun α r => r * c α P μ) K (∑ i, a i • f i) (Kp G) (oneP G) =
        ∑ i, a i * w.sum fun α r => r * cxTotalM G v (c α) K (f i) (Kp G) (oneP G)
def TestOf : Prop :=
  ∀ (H : Type) [Group H] (K : Subgroup H) (f : H → ℂ), f ∈ Formalism.UG.Hecke ℂ K →
    IsTest (MonoidHom.id H) K K f ∧ ∀ k ∈ K, ∀ k' ∈ K, ∀ g, f (k * g * k') = f g
def TestOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) (Kp G) (oneP G) ∧
    ∀ k ∈ Kp G, ∀ k' ∈ Kp G, ∀ g, oneP G (k * g * k') = oneP G g
def GroupTop : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : GlobalTheory.LKGeo.Link D G) (lam : (D.F →+* ℂ) → Fin G.n → ℕ)
    (i₀ : Fin D.a) (h : Fin G.n → ℕ), IsHExp (D.tau i₀) (epsOf D) lam h →
    ∃ k₀, ∀ k, k₀ ≤ k → ∃ c : (Fin k → 𝓞 D.F) →₀ ℂ, (∀ α ∈ c.support, ∀ s, α s ≠ 0 ∧ (2 : 𝓞 D.F) ∣ α s) ∧
      (D.a = 1 → G.a = 1 → Odd G.n → ∀ v : InfinitePlace G.F, sigPosH (G.gram_herm v) = 1 →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ξ : Representation ℂ (G.Cˣ × ℚˣ) V),
        IsWt L lam ξ → ∀ (Lv : G.Level) (f : G.GAf → ℂ), f ∈ Formalism.UG.Hecke ℂ Lv.K.toSubgroup → Good G Lv.K.toSubgroup f →
        ∀ y : ℂ, cxTotalM G v (fun P μ => c.sum fun α r => r * cW L i₀ v α y P μ) Lv.K.toSubgroup f (Kp G) (oneP G) =
          dTrace G ξ Lv.K.toSubgroup f (Kp G) (oneP G) * ∑ i, y ^ h i)
def IsSemi (σ : ℂ ≃+* ℂ) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : V ≃+ V') : Prop :=
  ∀ (c : ℂ) (x : V), e (c • x) = σ c • e x
def TraceSemi : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : V ≃+ V'), IsSemi σ e →
    ∀ (T : Module.End ℂ V) (T' : Module.End ℂ V'), (∀ x, e (T x) = T' (e x)) →
      LinearMap.trace ℂ V' T' = σ (LinearMap.trace ℂ V T)
def ConjRep : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ξ : Representation ℂ Γ V),
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (_ : FiniteDimensional ℂ V') (ξ' : Representation ℂ Γ V')
      (e : V ≃+ V'), IsSemi σ e ∧ ∀ g x, e (ξ g x) = ξ' g (e x)
def HeckeTraceSemi : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (Γ H V V' : Type) [Group Γ] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (ξ : Representation ℂ Γ V) (ξ' : Representation ℂ Γ V') (e : V ≃+ V'), IsSemi σ e → (∀ g x, e (ξ g x) = ξ' g (e x)) →
    ∀ (ι : Γ →* H) (K : Subgroup H) (F : H → ℂ),
      HeckeTraceForms.heckeTrace ι K ξ' (fun h => σ (F h)) = σ (HeckeTraceForms.heckeTrace ι K ξ F)
def GoodConj : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (p : ℕ) [Fact p.Prime] (G : HTGroup p) (K : Subgroup G.GAf) (f : G.GAf → ℂ),
    Good G K f → Good G K fun g => σ (f g)
def SchWConj : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (F : Type) [Field F] [NumberField F] (n : ℕ) (lam : (F →+* ℂ) → Fin n → ℕ) (χ : F[X]),
    schW (conjWt σ lam) χ = σ (schW lam χ)
def PolyFnConj : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (H J : Type) [Group H] (K : Subgroup H) (ψ : J → H → ℂ) (f : H → ℂ),
    (∀ w : List J, wordFn K (fun j g => σ (ψ j g)) w (fun g => σ (f g)) = fun g => σ (wordFn K ψ w f g)) ∧
    (∀ s : List J →₀ ℂ, polyFn K (fun j g => σ (ψ j g)) (wmap σ.toRingHom s) (fun g => σ (f g)) =
      fun g => σ (polyFn K ψ s f g)) ∧
    ∀ a s : List J →₀ ℂ, wmap σ.toRingHom (wmul a s) = wmul (wmap σ.toRingHom a) (wmap σ.toRingHom s)
def SpecConj : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : GlobalTheory.LKGeo.Link D G)
    (lam : (D.F →+* ℂ) → Fin G.n → ℕ) (K : Subgroup G.GAf) (J : Type) (ψ : J → G.GAf → ℂ) (θ : J → ℂ) (f : G.GAf → ℂ),
    Spec L lam K ψ θ f → Spec L (conjWt σ lam) K (fun j g => σ (ψ j g)) (fun j => σ (θ j)) fun g => σ (f g)
end UpperTheory.Gal.LocalSmoothExtension


