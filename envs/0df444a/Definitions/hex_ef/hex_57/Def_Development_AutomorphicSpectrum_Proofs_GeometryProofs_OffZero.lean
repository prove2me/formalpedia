-- Prove2me | Definitions.hex_ef.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OffZero
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_OffZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:50:49.974223+00:00
-- url     : https://prove2.me/theorems/ef5705ad-0d19-5080-9011-36a31cba804a
-- title:
--   Off Zero
-- statement:
--   Definitions and structural lemmas for Off Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OffZero.lean

import Mathlib
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValuationSubringComplexPrimeMemNonunits
import Definitions.hex_2d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumSumAndAllSignatures
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_0b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnfFamily
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HolExt
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompHS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
def Reads (V : Unf Xo c σ r) (T : TorFlag Xo c) (e : Ix D → ℤ) (k : V.Comp) (P : Frame (V.X k).Ψ r → ℂ)
    (h : (T.X.LL e).ι → GlobalTheory.CxPts (flagStr T.X) σ → ℂ) : Prop :=
  ∀ (x : Frame (V.X k).Ψ r) (hx : x ∈ (V.X k).dom) (i : T.X.F.J) (y : GlobalTheory.CxPts (flagStr T.X) σ)
    (hz : ⊤ ≤ (y.1 : Sp (Formalism.L2.Pj.CAt σ) ⟶ T.X.YY) ⁻¹ᵁ T.X.F.U i) (Q : FrPt Xo c (Formalism.L2.Pj.CAt σ)) (t : Ix D → (Formalism.L2.Pj.CAt σ)ˣ),
    T.X.ptY (V.un k ⟨x, hx⟩) = y.1 → @GlobalTheory.FlagMod.Frames.ChartFr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T.X.F (Formalism.L2.Pj.CAt σ) _ (instAlgebraCAt σ) i y.1 hz Q → FrBor t Q (V.un k ⟨x, hx⟩) →
    P x = toC (∏ ix, t ix ^ e ix).val * h i y
def OffZero (V : Unf Xo c σ r) (T : TorFlag Xo c) {e : Ix D → ℤ} (k : V.Comp)
    (h : (T.X.LL e).ι → GlobalTheory.CxPts (flagStr T.X) σ → ℂ) : Prop :=
  ∀ i (y : GlobalTheory.CxPts (flagStr T.X) σ), (∀ (x : Frame (V.X k).Ψ r) (hx : x ∈ (V.X k).dom),
    T.X.ptY (V.un k ⟨x, hx⟩) ≠ y.1) → h i y = 0
example (V : Unf Xo c σ r) (T : TorFlag Xo c) (e : Ix D → ℤ) (k : V.Comp) :
    Reads V T e k 0 (0 : (T.X.LL e).ι → GlobalTheory.CxPts (flagStr T.X) σ → ℂ) ∧ OffZero V T k
      (0 : (T.X.LL e).ι → GlobalTheory.CxPts (flagStr T.X) σ → ℂ) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => (mul_zero _).symm, fun _ _ _ => rfl⟩
end GlobalTheory.CompanionTheory.Ar.HolExt


