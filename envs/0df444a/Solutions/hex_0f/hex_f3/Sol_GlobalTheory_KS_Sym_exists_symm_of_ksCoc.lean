-- Prove2me | solution 1 for GlobalTheory.KS.Sym.exists_symm_of_ksCoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:53:13.450149+00:00
-- url     : https://prove2.me/submissions/d0089fc4-a256-4732-a9e0-fc29b1458463

import Mathlib
import Definitions.hex_40.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstFnCompSpMap
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_ce.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CechPrimitive
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSymmOfSquare
import Definitions.hex_a5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDerOfIsPushout
import Definitions.hex_e6.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsLieCombZero
import Definitions.hex_13.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSquareOfIsGrpPullback
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSymmOfKsCoc
import Theorems.hex_f4.hex_43.Thm_GlobalTheory_KS_Sym_exists_square_data
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_KS_DlogPol_dlog_independent
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_KS_InvField_main
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_68.hex_51.Thm_GlobalTheory_KS_Primitive_cech_primitive
import Theorems.hex_17.hex_a6.Thm_GlobalTheory_KS_Primitive_iSup_triple
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_KS_ProdLift_main
import Theorems.hex_51.hex_7c.Thm_GlobalTheory_KS_SquareField_main
import Theorems.hex_1c.hex_be.Thm_GlobalTheory_KS_Sym_diff_prod
import Theorems.hex_95.hex_48.Thm_GlobalTheory_KS_exists_isSymm_of_square
import Theorems.hex_24.hex_c0.Thm_GlobalTheory_KS_square_fibre_affine_opens
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.Sym
namespace GlobalTheory.KS.Sym
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (K : Type) [Field K] (P₀ : Out.PolAV (Sp K)) (g : ℕ) (v : Fin g → (epsR K ⟶ P₀.A)) (dd : Fin g → ∀ O : P₀.A.left.Opens, Γ(P₀.A.left, O) → Γ(P₀.A.left, O)), IsLieBasis v → (∀ a, IsInvDer (v a) (dd a)) → ∀ (R : Type) [CommRing R] (x₀ : R →+* K) (P : Out.PolAV (Sp R)) (m : P₀.A.left ⟶ P.A.left) (L : LB P.A.left) [Finite L.ι] (D : R → K) (d : L.ι → ∀ O : P.A.left.Opens, Γ(P.A.left, O) → Γ(P₀.A.left, m ⁻¹ᵁ O)) (θ φ : Fin g → C1 (fun i => m ⁻¹ᵁ L.U i)), IsGrpPullback P₀.A P.A (spMap x₀) m → L.IsLB → (∀ i, IsAffineOpen (L.U i)) → LBIso P₀.L (L.pull m) → KSCoc P₀.A.hom P.A.hom m D L.U dd d θ → IsDlog m L dd φ → ∃ Θ : Matrix (Fin g) (Fin g) K, Θ.IsSymm ∧ ∀ b, IsCob (fun i => m ⁻¹ᵁ L.U i) (θ b - lc P₀.A.hom (Θ b) φ) := by
  intro hLaws hLaws2 hGen K _ P₀ g v dd hv hdd R _ x₀ P m L _ D d θ φ hpb hL hU hiso hks hφ
  classical
  obtain ⟨⟨m₂, hsqr, hm₀, hbase⟩, hsep, hpull, haff, hinter⟩ := square_fibre_affine_opens K P₀ R x₀ P m hpb
  have hmb : m ≫ P.A.hom = P₀.A.hom ≫ spMap x₀ := hpb.1.w
  have hdl := (DlogPol.dlog_independent K P₀ g v dd hv hdd P.A.left m L hL hiso).2 φ hφ
  have hcov : ⨆ i, m ⁻¹ᵁ L.U i = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    have hx : m.base x ∈ ⨆ i, L.U i := by rw [hL.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  choose w hw using fun a => SquareField.main K P₀.A (v a) (dd a) (hv.1 a) (hdd a)
    (fst P₀.A P₀.A) (snd P₀.A P₀.A) (Or.inl ⟨rfl, rfl⟩)
  choose w' hw' using fun a => SquareField.main K P₀.A (v a) (dd a) (hv.1 a) (hdd a)
    (snd P₀.A P₀.A) (fst P₀.A P₀.A) (Or.inr ⟨rfl, rfl⟩)
  have hvf : ∀ a, IsVF (P₀.A ⊗ P₀.A).hom (w a) :=
    fun a => ⟨(hw a).1, (hw a).2.1, (hw a).2.2.1, (hw a).2.2.2.1⟩
  have hvf' : ∀ a, IsVF (P₀.A ⊗ P₀.A).hom (w' a) :=
    fun a => ⟨(hw' a).1, (hw' a).2.1, (hw' a).2.2.1, (hw' a).2.2.2.1⟩
  have hPL := fun (W W' : P.A.left.Opens) (hW : IsAffineOpen W) (hW' : IsAffineOpen W') =>
    ProdLift.main K R x₀ P.A P₀.A m m₂ D W W' hmb hsqr hW hW' _ rfl
  choose d₂ hd₂ using fun i j => (hPL (L.U i) (L.U j) (hU i) (hU j)).1 (d i) (d j) (hks.der i) (hks.der j)
  have df : ∀ i i' j O, O ≤ (fst P.A P.A).left ⁻¹ᵁ (L.U i ⊓ L.U i') ⊓ (snd P.A P.A).left ⁻¹ᵁ L.U j →
      ∀ f : Γ((P.A ⊗ P.A).left, O), d₂ i' j O f - d₂ i j O f =
        ∑ a, pbT (fst P₀.A P₀.A).left (θ a i i') _ * w a _ (pbT m₂ f _) :=
    fun i i' j O hO f => diff_prod x₀ (hks.der i) (hks.der i') (hks.der j) (hU i) (hU i') (hU j) hbase
      (hd₂ i j).1 (hd₂ i' j).1 hsqr.1 hsqr.2 inf_le_left inf_le_left inf_le_right inf_le_right
      (Q₀ := (fst P.A P.A).left ⁻¹ᵁ (L.U i ⊓ L.U i') ⊓ (snd P.A P.A).left ⁻¹ᵁ L.U j)
      (fun x hx => And.intro hx.1.1 hx.2) (fun x hx => And.intro hx.1.2 hx.2)
      (hd₂ i j).2.1 (hd₂ i j).2.2 (hd₂ i' j).2.1 (hd₂ i' j).2.2
      (hPL (L.U i ⊓ L.U i') (L.U j) (hinter _ _ (hU i) (hU i')) (hU j)).2
      (fun a => θ a i i') (fun f => hks.diff i i' _ le_rfl f) hvf
      (fun a => (hw a).2.2.2.2.2.1) (fun a => (hw a).2.2.2.2.2.2) O hO f
  have df' : ∀ i j j' O, O ≤ (fst P.A P.A).left ⁻¹ᵁ L.U i ⊓ (snd P.A P.A).left ⁻¹ᵁ (L.U j ⊓ L.U j') →
      ∀ f : Γ((P.A ⊗ P.A).left, O), d₂ i j' O f - d₂ i j O f =
        ∑ a, pbT (snd P₀.A P₀.A).left (θ a j j') _ * w' a _ (pbT m₂ f _) :=
    fun i j j' O hO f => diff_prod x₀ (hks.der j) (hks.der j') (hks.der i) (hU j) (hU j') (hU i) hbase
      (hd₂ i j).1 (hd₂ i j').1 hsqr.2 hsqr.1 inf_le_right inf_le_right inf_le_left inf_le_left
      (Q₀ := (fst P.A P.A).left ⁻¹ᵁ L.U i ⊓ (snd P.A P.A).left ⁻¹ᵁ (L.U j ⊓ L.U j'))
      (fun x hx => And.intro hx.1 hx.2.1) (fun x hx => And.intro hx.1 hx.2.2)
      (hd₂ i j).2.2 (hd₂ i j).2.1 (hd₂ i j').2.2 (hd₂ i j').2.1
      (fun a b ha hb h1 h2 => (hPL (L.U i) (L.U j ⊓ L.U j') (hU i) (hinter _ _ (hU j) (hU j'))).2 a b ha hb h2 h1)
      (fun a => θ a j j') (fun f => hks.diff j j' _ le_rfl f) hvf'
      (fun a => (hw' a).2.2.2.2.2.1) (fun a => (hw' a).2.2.2.2.2.2) O hO f
  have prim := fun a => Primitive.cech_primitive hLaws hLaws2 hGen K P₀ L.ι (fun i => m ⁻¹ᵁ L.U i) (φ a) hcov (hdl.1 a)
  obtain ⟨k, e, e', hk, he, he', hki, hkj⟩ := exists_square_data hm₀ hsqr.1 hsqr.2 hL (fun i j => (hd₂ i j).1)
    hφ hdl.1 hvf hvf' (fun a => (hw a).2.2.2.2.1) (fun a => (hw a).2.2.2.2.2.1) (fun a => (hw a).2.2.2.2.2.2)
    (fun a => (hw' a).2.2.2.2.1) (fun a => (hw' a).2.2.2.2.2.1) (fun a => (hw' a).2.2.2.2.2.2) df df' _
    (fun α => le_rfl) prim
  exact exists_isSymm_of_square K P₀.A.left (P₀.A ⊗ P₀.A).left P₀.A.hom (fst P₀.A P₀.A).left (snd P₀.A P₀.A).left
    L.ι (fun i => m ⁻¹ᵁ L.U i) g θ φ hsep hpull (fun i => haff _ (hU i)) hdl.2 _ _ k e e'
    (Primitive.iSup_triple hcov _ _ _) hk he he' hki hkj
end GlobalTheory.KS.Sym
