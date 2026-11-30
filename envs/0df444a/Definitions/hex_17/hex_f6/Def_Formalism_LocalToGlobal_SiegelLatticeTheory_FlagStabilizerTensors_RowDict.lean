-- Prove2me | Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T15:11:03.344243+00:00
-- url     : https://prove2.me/theorems/17f65180-eb1e-5a7a-b0e8-0feabf6ee6ed
-- title:
--   Row Dict
-- statement:
--   Definitions and structural lemmas for Row Dict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RowDict.lean

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_ae.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DstarEq
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct
open Matrix
namespace Formalism.L2.SG.RowDict
section Conj
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
def conjL : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ where
  toFun := star
  invFun := star
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g), Lp.coeFn_star f,
      Lp.coeFn_star g] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.star_apply, h2, Pi.add_apply, Pi.add_apply, h4, h5, Pi.star_apply, Pi.star_apply, star_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul ((starRingEnd ℂ) c) (star f),
      Lp.coeFn_star f] with x h1 h2 h3 h4
    rw [h1, h3, Pi.star_apply, h2, Pi.smul_apply, Pi.smul_apply, h4, Pi.star_apply, smul_eq_mul, smul_eq_mul,
      star_mul', starRingEnd_apply]
  left_inv f := star_star f
  right_inv f := star_star f
  norm_map' f := by
    show ‖star f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]
end Conj
section Good
variable {D : D7} (X : HidaSetting D)
def wLat (w : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E)) : Submodule (𝓞 X.B.I.E) (Fin X.B.I.n → X.B.I.E) :=
  Submodule.span (𝓞 X.B.I.E) {z | ∃ a : 𝓞 X.B.I.E, (∃ b ∈ w.asIdeal, X.ιE (a : X.B.I.E) = (b : D.host.E)) ∧
    ∃ y ∈ X.B.I.L, z = (a : X.B.I.E) • y}
abbrev wLf (w : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E)) :
    Submodule (IntAf X.B.I.F X.B.I.E) (Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) :=
  lamAf (F := X.B.I.F) (wLat X w)
def IsRedBasis (w : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E)) (b : Fin D.R.r → (Fin X.B.I.n → X.B.I.E)) :
    Prop :=
  (∀ i, b i ∈ X.B.I.L) ∧ ∀ y ∈ X.B.I.L, ∃ c : Fin D.R.r → ℤ, y - ∑ i, (c i : X.B.I.E) • b i ∈ wLat X w
def RedMat (w : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E)) (g : ℕ) (x : X.B.I.Gf)
    (M : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod g)) : Prop :=
  ∃ b, IsRedBasis X w b ∧ ∀ i, X.B.I.fmat x *ᵥ incl X.B.I (b i) -
    ∑ j, (((M j i).val : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • incl X.B.I (b j) ∈ wLf X w
def GoodAt (x : X.B.I.Gf) (γ : G0g D.nd) : Prop :=
  ∀ kv : (Σ k : Fin 2, D.nd.PlG k),
    RedMat X (D.naut.plGw kv.1 kv.2) (D.host.g kv.1) x ((γ kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
      Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))
open Classical in

def eg (x : X.B.I.Gf) : ℂ :=
  if h : x ∈ X.B.I.Kset ∧ ∃ γ : G0g D.nd, GoodAt X x γ then
    D.ntypes.e0.coeff (Classical.choose h.2) / ((X.B.μf (X.B.I.Kg X.B.g)).toReal : ℂ)
  else 0
def RedExists : Prop := ∀ x ∈ X.B.I.Kset, ∃ γ : G0g D.nd, GoodAt X x γ
def EgWellDef : Prop :=
  ∀ x (γ γ' : G0g D.nd), GoodAt X x γ → GoodAt X x γ' → D.ntypes.e0.coeff γ = D.ntypes.e0.coeff γ'
def IdempotentRealFixed (D : D7) : Prop := ∀ γ : G0g D.nd, star (D.ntypes.e0.coeff γ) = D.ntypes.e0.coeff γ
structure GoodOp where
  Rg : X.B.I.L2 X.B.μf X.B.fund →L[ℂ] X.B.I.L2 X.B.μf X.B.fund
  Rg_spec : X.B.I.IsRConvF X.B.μf X.B.fund X.B.R (eg X) Rg
end Good
section Rows
open Formalism.L2.SG.ProjRows
variable {D : D7} (X : HidaSetting D)
abbrev L2X : Type := X.B.I.L2 X.B.μf X.B.fund
abbrev muX : Measure X.B.I.GA := (X.B.I.muA X.B.μf).restrict X.B.fund
def goodSub (G : GoodOp X) : Submodule ℂ (L2X X) :=
  HHX X ⊓ LinearMap.ker ((G.Rg : L2X X →ₗ[ℂ] L2X X) - LinearMap.id)
def EEC (G : GoodOp X) : Submodule ℂ (L2X X) :=
  (goodSub X G).comap (conjL (muX X)).toLinearEquiv.toLinearMap
theorem mem_EEC (G : GoodOp X) (F : L2X X) : F ∈ EEC X G ↔ star F ∈ goodSub X G := Iff.rfl
def conjHH (G : GoodOp X) : EEC X G →ₗᵢ⋆[ℂ] HHX X where
  toFun F := ⟨star (F : L2X X), ((mem_EEC X G F).1 F.2).1⟩
  map_add' F F' := Subtype.ext (by
    show star ((F : L2X X) + F') = star (F : L2X X) + star (F' : L2X X)
    exact (conjL (muX X)).map_add _ _)
  map_smul' c F := Subtype.ext (by
    show star (c • (F : L2X X)) = (starRingEnd ℂ c) • star (F : L2X X)
    exact (conjL (muX X)).map_smulₛₗ c _)
  norm_map' F := by
    show ‖star (F : L2X X)‖ = ‖(F : L2X X)‖
    exact (conjL (muX X)).norm_map _
end Rows
def IsConjOnto {E W H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (s : E → H) (c : W →ₗᵢ⋆[ℂ] H) : Prop :=
  ∃ j : E ≃ₗᵢ[ℂ] W, ∀ F, s F = c (j F)
section Comparison₂
open Formalism.L2.SG.ProjRows
variable {D : D7} (X : HidaSetting D)
def RowDictTie (G : GoodOp X) (ι : D.s.HH ≃ₗᵢ[ℂ] HHX X) : Prop :=
  IsConjOnto (fun F : D.what₂.EE => ι (D.sEE F)) (conjHH X G)
def EEB (G : GoodOp X) : Submodule ℂ (L2X X) :=
  (HHX X).comap (conjL (muX X)).toLinearEquiv.toLinearMap ⊓ LinearMap.ker ((G.Rg : L2X X →ₗ[ℂ] L2X X) - LinearMap.id)
def RgReal (G : GoodOp X) : Prop := ∀ φ : L2X X, star (G.Rg φ) = G.Rg (star φ)
def DstarAgree : Prop :=
  Formalism.MainNotions.StandardLattice.DstarD D =
    X.B.I.Dstar (∏ v, fdegOf (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v) (X.B.w v)) X.B.μf X.B.fund X.B.e
end Comparison₂
end Formalism.L2.SG.RowDict


