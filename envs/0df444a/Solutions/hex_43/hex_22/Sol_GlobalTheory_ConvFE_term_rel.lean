-- Prove2me | solution 1 for GlobalTheory.ConvFE.term_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:25.418803+00:00
-- url     : https://prove2.me/submissions/5c1a67f8-c43d-403d-8ca4-3a2e200acdab

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_b1.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuesNatural
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumRel
import Definitions.hex_fd.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConvTermFe
import Definitions.hex_48.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecRelationDescends
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelationOfFiniteLevels
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenT
import Definitions.hex_f7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalSecScale
import Theorems.hex_53.hex_24.Thm_GlobalTheory_ConvFE_whisker_trT
import Theorems.hex_86.hex_96.Thm_GlobalTheory_ConvFE_term_val
import Theorems.hex_fd.hex_f2.Thm_GlobalTheory_ConvTermFE_conv_term_fe
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.ConvFE
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ConvFE
theorem _root_.solution (hG : GlobalFnsSt) (hB : D.TauBimult) {W : Type} [CommRing W] [Algebra R W]
    {φ : TF (R := R) F ⟶ TA R W} {k l : ℕ}
    {f : ∀ α, SecBT D (TA R W) k α} {g : ∀ α, SecBT D (TA R W) l α} {s : Raw D F k} {s' : Raw D F l}
    (hf : PullB D F φ k f s) (hg : PullB D F φ l g s') (hs : DegPre.FamFE D F k s) (hs' : DegPre.FamFE D F l s')
    (a a' : Multiplicative D.X →* Wˣ) (mu α β : D.X)
    (ha : a (Multiplicative.ofAdd (k • mu)) * a' (Multiplicative.ofAdd (l • mu)) = 1)
    {p : SecBT D (TA R W) (k + l) α} (hp : IsProdB (twist a f β) (twist a' g (α - β)) p)
    {p' : SecBT D (TA R W) (k + l) (α + (k + l) • mu)}
    (hp' : IsProdB (twist a f (β + k • mu)) (twist a' g (α + (k + l) • mu - (β + k • mu))) p')
    (u : LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D F (k + l) α mu) (DegPre.deltaε (k + l)))) (hu : u.IsGen)
    (hc : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (DegPre.zF D F).left) (DegPre.famMult D F (k + l) mu α))
    (z : (DegPre.BF D F).left) {J} (hJ : Good D.P.L z J) :
    sval p' (φ ▷ D.P.A).left z J =
      sval p ((φ ▷ D.P.A).left ≫ (trT D (toUnit _ ≫ D.c mu)).left) z J * (val u (𝟙 _) z J).val := by
  have hγ : α + (k + l) • mu - (β + k • mu) = α - β + l • mu := by rw [add_nsmul]; abel
  have e₁ := term_val hf hg a a' hp' (𝟙 (DegPre.BF D F)) z hJ
  have e₂ := term_val hf hg a a' hp (𝟙 (DegPre.BF D F) ≫ DegPre.trF D F mu) z hJ
  have e₃ := ConvTermFE.conv_term_fe hG R D hB F k l s s' hs hs' mu α β (α - β) _ _ (add_sub_cancel _ _) rfl hγ u hu hc
    _ (𝟙 (DegPre.BF D F)) z J hJ
  have e₄ : (𝟙 (DegPre.BF D F) ≫ DegPre.trF D F mu) ≫ fst _ _ ≫ φ = 𝟙 (DegPre.BF D F) ≫ fst _ _ ≫ φ := by
    rw [Category.id_comp, Category.id_comp, DegPre.trF, lift_fst_assoc]
  have e₅ : a (Multiplicative.ofAdd (β + k • mu)) * a' (Multiplicative.ofAdd (α + (k + l) • mu - (β + k • mu))) =
      a (Multiplicative.ofAdd β) * a' (Multiplicative.ofAdd (α - β)) := by
    rw [hγ, ofAdd_add, ofAdd_add, map_mul, map_mul, _root_.mul_mul_mul_comm, ha, _root_.mul_one]
  have e₆ : (φ ▷ D.P.A).left ≫ (trT D (toUnit _ ≫ D.c mu)).left =
      ((𝟙 (DegPre.BF D F) ≫ DegPre.trF D F mu) ≫ φ ▷ D.P.A).left := by
    rw [Category.id_comp, ← whisker_trT, Over.comp_left]
  rw [e₅, e₃, Category.id_comp (φ ▷ D.P.A)] at e₁
  rw [e₄] at e₂
  rw [e₆, e₁, e₂]
  exact (_root_.mul_assoc _ _ _).symm
end GlobalTheory.ConvFE
