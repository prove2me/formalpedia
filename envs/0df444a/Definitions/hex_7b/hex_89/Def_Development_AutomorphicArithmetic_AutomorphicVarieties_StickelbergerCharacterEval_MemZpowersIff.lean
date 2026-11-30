-- Prove2me | Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:49:46.618172+00:00
-- url     : https://prove2.me/theorems/7b89d793-31c6-4a16-bd3e-14e595d23b7c
-- title:
--   Mem Zpowers Iff
-- statement:
--   Definitions and structural lemmas for Mem Zpowers Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
section Ring
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
def rel (c : Γ) (ε : ℤ) : MonoidAlgebra A Γ := MonoidAlgebra.single c 1 - (ε : MonoidAlgebra A Γ)
abbrev Rq (c : Γ) (ε : ℤ) : Type := MonoidAlgebra A Γ ⧸ Ideal.span {rel A c ε}
abbrev Rqz (c : Γ) (ε : ℤ) (z : MonoidAlgebra A Γ) : Type := MonoidAlgebra A Γ ⧸ Ideal.span {rel A c ε, z}
abbrev cls (c : Γ) (ε : ℤ) : MonoidAlgebra A Γ →+* Rq A c ε := Ideal.Quotient.mk _
variable {A}
def Qc (c : Γ) : Type := Γ ⧸ Subgroup.zpowers c
instance (c : Γ) : DecidableEq (Qc c) := Classical.decEq _
instance (c : Γ) : Inhabited (Qc c) := ⟨(QuotientGroup.mk 1 : Γ ⧸ Subgroup.zpowers c)⟩
instance [Finite Γ] (c : Γ) : Fintype (Qc c) := @Fintype.ofFinite (Γ ⧸ Subgroup.zpowers c) inferInstance
def Qc.mk (c : Γ) (g : Γ) : Qc c := (QuotientGroup.mk g : Γ ⧸ Subgroup.zpowers c)
def rep {c : Γ} (i : Qc c) : Γ := Quotient.out (i : Γ ⧸ Subgroup.zpowers c)
def coord (c : Γ) (ε : ℤ) (w : MonoidAlgebra A Γ) : Qc c → A :=
  fun i => w.coeff (rep i) + (ε : A) * w.coeff (c * rep i)
def mat (c : Γ) (ε : ℤ) (z : MonoidAlgebra A Γ) : Matrix (Qc c) (Qc c) A :=
  Matrix.of fun i j => z.coeff (rep i * (rep j)⁻¹) + (ε : A) * z.coeff (c * (rep i * (rep j)⁻¹))
def detR [Finite Γ] (c : Γ) (ε : ℤ) (z : MonoidAlgebra A Γ) : A := (mat c ε z).det
end Ring
section Chars
variable {Γ : Type} [CommGroup Γ]
def Ch (Ω : Type) [Field Ω] (c : Γ) (ε : ℤ) : Type := {χ : Γ →* Ωˣ // ((χ c : Ωˣ) : Ω) = (ε : Ω)}
instance (Ω : Type) [Field Ω] (c : Γ) : Inhabited (Ch Ω c 1) := ⟨⟨1, by simp⟩⟩
instance (Ω : Type) [Field Ω] (c : Γ) (ε : ℤ) : DecidableEq (Ch Ω c ε) := Classical.decEq _
instance [Finite Γ] (Ω : Type) [Field Ω] (c : Γ) (ε : ℤ) : Fintype (Ch Ω c ε) :=
  @Fintype.ofFinite {χ : Γ →* Ωˣ // ((χ c : Ωˣ) : Ω) = (ε : Ω)} inferInstance
def ev (A : Type) [CommRing A] {Ω : Type} [Field Ω] [Algebra A Ω] (χ : Γ →* Ωˣ) : MonoidAlgebra A Γ →ₐ[A] Ω :=
  MonoidAlgebra.lift A Ω Γ ((Units.coeHom Ω).comp χ)
def dirOf {N : ℕ} {Ω : Type} [Field Ω] (π : (ZMod N)ˣ →* Γ) (χ : Γ →* Ωˣ) : DirichletCharacter Ω N :=
  MulChar.ofUnitHom (χ⁻¹.comp π)
end Chars
def InPow (l : ℕ) [Fact l.Prime] (t : ℕ) (x : ℚ) : Prop := x / (l : ℚ) ^ t ∈ Zl l
def denY (N k : ℕ) : ℕ := N * k * (k + 1).factorial
def sizeY (N a k : ℕ) : ℕ := 2 * a ^ k * N ^ k * k.factorial
def bdX (N a k : ℕ) : ℕ := denY N k * sizeY N a k
def BD (r N a e : ℕ) : ℝ :=
  r * ((e + 2) * Real.logb 2 N + (e + 1) * Real.logb 2 a + 1 +
    Real.logb 2 ((e + 1) * (e + 1).factorial * (e + 2).factorial))
end UpperTheory.V.B5
end


