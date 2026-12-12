-- Prove2me | Definitions.hex_f9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLab
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLab
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:19:14.527344+00:00
-- url     : https://prove2.me/theorems/f96a9c6d-7632-5854-80f2-ddbddef1bb9e
-- title:
--   Is Lab
-- statement:
--   Definitions and structural lemmas for Is Lab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLab.lean

import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.Poinc.CenOrd
def IsLab {g n : ℕ} {F : SFam g n (zetaAway n)} {o' Ω : Type} [CommRing o'] [Field Ω] [Algebra o' Ω] {S : ThetaSys o' Ω}
    (ρ : S.Real) {s' : Sp S.R ⟶ Sp (cycAway n)} (c : SiegPre g n (zetaAway n) s') (pr : Fin 8 → (ρ.P.A ⟶ c.A))
    (φc : c.A.left ⟶ F.univ.A.left) (T : Trait F) (h : Sp (FractionRing T.V) ⟶ Sp S.R) (a : S.Gam) (v : Fin 8)
    (χ : T.D.toPre.X) : Prop :=
  ∃ (pk : QkPt T.D.toPre (AlgebraicClosure (FractionRing T.V)) (S.r * S.N))
    (z : TFK (R := T.V) (AlgebraicClosure (FractionRing T.V)) ⟶ T.A.A),
    pk.y = χ ∧ QkToAkU T.U.toUnifPre (AlgebraicClosure (FractionRing T.V)) (S.r * S.N) pk z ∧
      z.left ≫ T.α = spMap (algebraMap (FractionRing T.V) (AlgebraicClosure (FractionRing T.V))) ≫ h ≫
        (ρ.pt a ≫ pr v).left ≫ φc
end GlobalTheory.Poinc.CenOrd


