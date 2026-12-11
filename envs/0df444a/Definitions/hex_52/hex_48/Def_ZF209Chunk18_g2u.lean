-- Prove2me | Definitions.hex_52.hex_48.Def_ZF209Chunk18_g2u
-- name    : ZF209Chunk18_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:13:31.133654+00:00
-- url     : https://prove2.me/theorems/5248f313-1252-5713-832f-275e39cc9a97
-- title:
--   ZF209Chunk18_g2u
-- statement:
--   ZF209Chunk18_g2u is a chunk in the ZF209 development, following the published ZF209Chunk17_g2u chunk. It continues the ZF209 argument, importing only that published predecessor chunk.

module

public import Definitions.hex_c4.hex_85.Def_ZF209Chunk17_g2u

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: LiteralRadix8ModelAlignment (from ProofSources/LiteralRadix8ModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalLe_order (a b : M) : t47 a b ↔ a≤b := by
 classical
 simp [t47,t9,t1,t8,t10,t44,le_iff_exists_add,eq_comm]
lemma literalLt_order (a b : M) : t48 a b ↔ a<b := by
 change t47 (a+1) b ↔ a<b
 rw [literalLe_order,succ_le_iff_lt]
lemma literalDivMod_equation (n d : M) : d*t56 n d+t57 n d=n := p1077 n d
lemma literalMod_lt (n d : M) (hd : d≠0) : t57 n d<d := by
 apply (literalLt_order _ _).mp
 apply p1078 n d
 exact hd
lemma literalDiv8_value (n : M) : t56 n 8=graphValue radix8QuotientGraph radix8QuotientGraph_total ![n] := by
 apply (graphValue_spec radix8QuotientGraph radix8QuotientGraph_total _ _).mp
 apply (radix8QuotientGraph_eval _ _).mpr
 exact ⟨t57 n 8,literalMod_lt n 8 (by simp),(literalDivMod_equation n 8).symm⟩
lemma literalMod8_value (n : M) : t57 n 8=graphValue radix8ResidueGraph radix8ResidueGraph_total ![n] := by
 apply (graphValue_spec radix8ResidueGraph radix8ResidueGraph_total _ _).mp
 apply (radix8ResidueGraph_eval _ _).mpr
 exact ⟨literalMod_lt n 8 (by simp),t56 n 8,(literalDivMod_equation n 8).symm⟩
end ZF209.MM0ModelReplay
end

section
/-! unit: LiteralPsetModelAlignment (from ProofSources/LiteralPsetModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalPset_beta (b c k : M) : t109 (t63 b c) k ↔ mm0BetaMembership b c k := by
 classical
 have h := p1886 b k c
 simp [t3,t2,t0,t1,t8,t16,t58,t9,t10,t45,t29,t28,literalLt_order,literalLe_order,
 mm0BetaMembership,and_assoc,add_comm] at h ⊢
 constructor
 · intro hp
   obtain ⟨hb,hc,hd,q,hq⟩ := h.1 hp
   exact ⟨hb,pos_iff_ne_zero.mpr hc,hd,q,hq⟩
 · rintro ⟨hb,hc,hd,q,hq⟩
   exact h.2 hb (ne_of_gt hc) hd q hq
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1892 (from ProofSources/ModelReplay1892.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1892 psetsep
theorem p1892 (e : Nat → M) (a1 : M) (a3 : M → Prop) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a3 (v 0))) : (t9 (M := M) (fun x0_0 : M => (t17 (M := M) (t109 (M := M) x0_0) (t15 (M := M) (fun x2_0 : M => (t2 (t48 (M := M) x2_0 (a1)) (a3 x2_0))))))) := by
  let e0 (u0 : M) : Prop := (t10 (M := M) u0 (a1))
  let e1 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e2 (u0 : M) : Prop := (t48 (M := M) u0 (a1))
  let e3 (u0 : M) (u1 : M) : Prop := (t2 (e1 u0 u1) (a3 u1))
  let e4 (u0 : M) : Prop := (t2 (e2 u0) (a3 u0))
  let e5 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e6 (u0 : M) (u1 : M) : (M → Prop) := (t109 (M := M) (e5 u0 u1))
  let e7 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e3 u0 x0_0)))
  let e8  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e4 x0_0)))
  let e9  : M := (t28 (M := M))
  let e10 (u0 : M) : Prop := (t48 (M := M) (e9) u0)
  let e11 (u0 : M) (u1 : M) (u2 : M) : Prop := (t17 (M := M) (e6 u1 u2) (e7 u0))
  let e12 (u0 : M) (u1 : M) : Prop := (t17 (M := M) (e6 u0 u1) (e8))
  let e13 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e10 u2) (e11 u0 u1 u2))
  let e14 (u0 : M) (u1 : M) : Prop := (t2 (e10 u1) (e12 u0 u1))
  let e15 (u0 : M) : Prop := (t10 (M := M) u0 (e9))
  let e16 (u0 : M) : Prop := (t48 (M := M) u0 (e9))
  let e17 (u0 : M) : Prop := (t2 (e16 u0) (a3 u0))
  let e18  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e17 x0_0)))
  let e19 (u0 : M) (u1 : M) : Prop := (t17 (M := M) (e6 u0 u1) (e18))
  let e20 (u0 : M) (u1 : M) : Prop := (t2 (e10 u1) (e19 u0 u1))
  let e21 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e22 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e23 (u0 : M) (u1 : M) : Prop := (t2 (e22 u0 u1) (a3 u1))
  let e24 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e23 u0 x0_0)))
  let e25 (u0 : M) (u1 : M) (u2 : M) : Prop := (t17 (M := M) (e6 u0 u1) (e24 u2))
  let e26 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e10 u1) (e25 u0 u1 u2))
  let e27 (u0 : M) : M := (t29 (M := M) u0)
  let e28 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e27 u1))
  let e29 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 (e27 u0))
  let e30 (u0 : M) (u1 : M) : Prop := (t2 (e29 u0 u1) (a3 u1))
  let e31 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e30 u0 x0_0)))
  let e32 (u0 : M) (u1 : M) (u2 : M) : Prop := (t17 (M := M) (e6 u0 u1) (e31 u2))
  let e33 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e10 u1) (e32 u0 u1 u2))
  let e34  : M := (t30 (M := M))
  let e35 (u0 : M) : Prop := (t10 (M := M) u0 (e34))
  let e36 (u0 : M) : M := (t63 (M := M) u0 (e34))
  let e37 (u0 : M) : (M → Prop) := (t109 (M := M) (e36 u0))
  let e38  : Prop := (t48 (M := M) (e9) (e34))
  let e39 (u0 : M) : Prop := (t17 (M := M) (e37 u0) (e18))
  let e40 (u0 : M) : Prop := (t2 (e38) (e39 u0))
  let e41 (u0 : M) : Prop := (t0 (e39 u0) (e40 u0))
  let e42 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (e37 u0))
  let e43 (u0 : M) (u1 : M) : Prop := (t1 (e42 u0 u1))
  let e44 (u0 : M) : Prop := (t1 (e17 u0))
  let e45 (u0 : M) (u1 : M) : Prop := (t3 (e42 u0 u1) (e17 u1))
  let e46 (u0 : M) (u1 : M) : Prop := (t0 (e44 u1) (e45 u0 u1))
  let e47 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e20 u0 x0_0)))
  let e48 (u0 : M) : Prop := (t48 (M := M) (e9) u0)
  let e49 (u0 : M) : Prop := (t48 (M := M) (e9) u0)
  let e50 (u0 : M) : Prop := (t47 (M := M) u0 (a1))
  let e51 (u0 : M) : Prop := (t2 (e49 u0) (e50 u0))
  let e52 (u0 : M) (u1 : M) : Prop := (t58 (M := M) u1 u0)
  let e53 (u0 : M) (u1 : M) : Prop := (t0 (e51 u1) (e52 u0 u1))
  let e54 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e53 u0 x0_0)))
  let e55 (u0 : M) : Prop := (t2 (e48 u0) (e54 u0))
  let e56 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 u1)
  let e57 (u0 : M) (u1 : M) : M := (t63 (M := M) u0 u1)
  let e58 (u0 : M) (u1 : M) : (M → Prop) := (t109 (M := M) (e57 u0 u1))
  let e59 (u0 : M) : Prop := (t48 (M := M) (e9) u0)
  let e60 (u0 : M) (u1 : M) (u2 : M) : Prop := (t17 (M := M) (e58 u0 u2) (e31 u1))
  let e61 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e59 u2) (e60 u0 u1 u2))
  let e62 (u0 : M) (u1 : M) : M := (t45 (M := M) u0 (e27 u1))
  let e63 (u0 : M) (u1 : M) : M := (t29 (M := M) (e62 u0 u1))
  let e64 (u0 : M) (u1 : M) (u2 : M) : M := (t45 (M := M) u1 (e63 u0 u2))
  let e65 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t10 (M := M) u3 (e64 u0 u1 u2))
  let e66 (u0 : M) (u1 : M) (u2 : M) : M := (t63 (M := M) u0 (e64 u0 u1 u2))
  let e67 (u0 : M) (u1 : M) (u2 : M) : (M → Prop) := (t109 (M := M) (e66 u0 u1 u2))
  let e68 (u0 : M) (u1 : M) (u2 : M) : Prop := (t48 (M := M) (e9) (e64 u0 u1 u2))
  let e69 (u0 : M) (u1 : M) (u2 : M) : Prop := (t17 (M := M) (e67 u0 u1 u2) (e31 u2))
  let e70 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e68 u0 u1 u2) (e69 u0 u1 u2))
  let e71 (u0 : M) : Prop := (t48 (M := M) u0 (a1))
  let e72 (u0 : M) (u1 : M) : Prop := (t2 (e55 u0) (e71 u1))
  let e73 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a3 x0_1)))
  let e74 (u0 : M) (u1 : M) : Prop := (t2 (e72 u0 u1) (e73 u1))
  let e75 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e74 u0 u2) (e26 u0 u1 u2))
  let e76 (u0 : M) (u1 : M) : Prop := (t48 (M := M) (e9) (e63 u0 u1))
  let e77 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e10 u1) (e76 u0 u2))
  let e78 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (e31 u0))
  let e79 (u0 : M) (u1 : M) : Prop := (t14 (M := M) u1 (fun x0_1 : M => (e30 u0 x0_1)))
  let e80 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 (e27 u0))
  let e81 (u0 : M) : Prop := (t14 (M := M) u0 (fun x0_1 : M => (a3 x0_1)))
  let e82 (u0 : M) (u1 : M) : Prop := (t2 (e80 u0 u1) (e81 u1))
  let e83 (u0 : M) (u1 : M) : Prop := (t3 (e78 u0 u1) (e79 u0 u1))
  let e84 (u0 : M) (u1 : M) : Prop := (t3 (e79 u0 u1) (e82 u0 u1))
  let e85 (u0 : M) (u1 : M) : Prop := (t3 (e78 u0 u1) (e82 u0 u1))
  let e86 (u0 : M) (u1 : M) : Prop := (t0 (e84 u0 u1) (e85 u0 u1))
  let e87 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e88 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e89 (u0 : M) : Prop := (t48 (M := M) (e9) u0)
  let e90 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 u0)
  let e91 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 u0)
  let e92 (u0 : M) (u1 : M) : Prop := (t2 (e49 u1) (e90 u0 u1))
  let e93 (u0 : M) (u1 : M) : Prop := (t2 (e89 u1) (e91 u0 u1))
  let e94 (u0 : M) (u1 : M) : Prop := (t58 (M := M) u1 u0)
  let e95 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e92 u1 u2) (e52 u0 u2))
  let e96 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e93 u1 u2) (e94 u0 u2))
  let e97 (u0 : M) : Prop := (t47 (M := M) u0 (e27 u0))
  let e98 (u0 : M) : Prop := (t47 (M := M) (e27 u0) (a1))
  let e99 (u0 : M) : Prop := (t47 (M := M) u0 (a1))
  let e100 (u0 : M) : Prop := (t0 (e98 u0) (e99 u0))
  let e101 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e75 u0 u1 u2) (e98 u2))
  let e102 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e95 u0 u1 x0_0)))
  let e103 (u0 : M) (u1 : M) : Prop := (t0 (e54 u0) (e102 u0 u1))
  let e104 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e96 u0 u1 x0_0)))
  let e105 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u1 (e24 u0))
  let e106 (u0 : M) (u1 : M) : Prop := (t14 (M := M) u1 (fun x0_1 : M => (e23 u0 x0_1)))
  let e107 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e108 (u0 : M) (u1 : M) : Prop := (t2 (e107 u0 u1) (e81 u1))
  let e109 (u0 : M) (u1 : M) : Prop := (t3 (e105 u0 u1) (e106 u0 u1))
  let e110 (u0 : M) (u1 : M) : Prop := (t3 (e106 u0 u1) (e108 u0 u1))
  let e111 (u0 : M) (u1 : M) : Prop := (t3 (e105 u0 u1) (e108 u0 u1))
  let e112 (u0 : M) (u1 : M) : Prop := (t0 (e110 u0 u1) (e111 u0 u1))
  let e113 (u0 : M) (u1 : M) (u2 : M) : Prop := (t16 (M := M) u2 (e6 u0 u1))
  let e114 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e115 (u0 : M) (u1 : M) : Prop := (t4 (e107 u0 u1) (e114 u0 u1))
  let e116 (u0 : M) (u1 : M) : Prop := (t2 (e115 u0 u1) (e81 u1))
  let e117 (u0 : M) (u1 : M) : Prop := (t2 (e114 u0 u1) (e73 u0))
  let e118 (u0 : M) (u1 : M) : Prop := (t4 (e108 u0 u1) (e117 u0 u1))
  let e119 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u1 u0)
  let e120 (u0 : M) (u1 : M) : Prop := (t3 (e119 u0 u1) (e80 u0 u1))
  let e121 (u0 : M) (u1 : M) : Prop := (t3 (e119 u0 u1) (e115 u0 u1))
  let e122 (u0 : M) (u1 : M) : Prop := (t3 (e80 u0 u1) (e115 u0 u1))
  let e123 (u0 : M) (u1 : M) : Prop := (t0 (e121 u0 u1) (e122 u0 u1))
  let e124 (u0 : M) (u1 : M) : Prop := (t3 (e82 u0 u1) (e116 u0 u1))
  let e125 (u0 : M) (u1 : M) : Prop := (t3 (e116 u0 u1) (e118 u0 u1))
  let e126 (u0 : M) (u1 : M) : Prop := (t3 (e82 u0 u1) (e118 u0 u1))
  let e127 (u0 : M) (u1 : M) : Prop := (t0 (e125 u0 u1) (e126 u0 u1))
  let e128 (u0 : M) (u1 : M) : Prop := (t2 (e114 u0 u1) (e81 u1))
  let e129 (u0 : M) (u1 : M) : Prop := (t4 (e108 u0 u1) (e128 u0 u1))
  let e130 (u0 : M) (u1 : M) : Prop := (t3 (e116 u0 u1) (e129 u0 u1))
  let e131 (u0 : M) (u1 : M) : Prop := (t3 (e129 u0 u1) (e118 u0 u1))
  let e132 (u0 : M) (u1 : M) : Prop := (t0 (e131 u0 u1) (e125 u0 u1))
  let e133 (u0 : M) (u1 : M) : Prop := (t3 (e81 u1) (e73 u0))
  let e134 (u0 : M) (u1 : M) : Prop := (t0 (e114 u0 u1) (e133 u0 u1))
  let e135 (u0 : M) (u1 : M) : Prop := (t3 (e128 u0 u1) (e117 u0 u1))
  let e136 (u0 : M) (u1 : M) : Prop := (t3 (e117 u0 u1) (e114 u0 u1))
  let e137 (u0 : M) (u1 : M) : Prop := (t4 (e108 u0 u1) (e114 u0 u1))
  let e138 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t4 (e113 u0 u1 u3) (e114 u2 u3))
  let e139 (u0 : M) (u1 : M) (u2 : M) (u3 : M) : Prop := (t16 (M := M) u3 (e67 u0 u1 u2))
  let e140 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e61 u0 u1 x0_0)))
  let e141 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e26 u0 x0_0 u1)))
  let e142 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e33 u0 x0_0 u1)))
  let e143 (u0 : M) (u1 : M) : Prop := (t0 (e117 u0 u1) (e73 u0))
  let e144 (u0 : M) : Prop := (t1 (e73 u0))
  let e145 (u0 : M) (u1 : M) : Prop := (t1 (e117 u0 u1))
  let e146 (u0 : M) (u1 : M) : Prop := (t0 (e144 u0) (e145 u0 u1))
  let e147 (u0 : M) (u1 : M) : Prop := (t2 (e72 u0 u1) (e144 u1))
  let e148 (u0 : M) (u1 : M) : Prop := (t3 (e118 u0 u1) (e108 u0 u1))
  let e149 (u0 : M) (u1 : M) : Prop := (t0 (e141 u0 u1) (e142 u0 u1))
  let e150 (u0 : M) (u1 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e13 u0 u1 x0_0)))
  let e151 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e14 u0 x0_0)))
  let e152 (u0 : M) (u1 : M) : Prop := (t2 (e55 u0) (e14 u0 u1))
  let e153 (u0 : M) (u1 : M) (u2 : M) : Prop := (t10 (M := M) u2 (e5 u0 u1))
  let e154 (u0 : M) : (M → Prop) := (t109 (M := M) u0)
  let e155 (u0 : M) (u1 : M) (u2 : M) : Prop := (t17 (M := M) (e154 u2) (e6 u0 u1))
  let e156 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e152 u0 u1) (e153 u0 u1 u2))
  let e157 (u0 : M) : Prop := (t17 (M := M) (e154 u0) (e8))
  let e158  : Prop := (t9 (M := M) (fun x0_0 : M => (e157 x0_0)))
  let e159  : Prop := (t9 (M := M) (fun x0_0 : M => (e55 x0_0)))
  let ee (b : M) : Nat → M := fun i => Nat.casesOn i b (fun i => Nat.casesOn i a1 e)
  let anteCertificate (b : M) : ZF209.MM0ModelPeano.FormulaCertificate (ee b) 1 (fun _ => e55 b) := {
    formula := (ZF209.MM0ModelPeano.psetAntecedent_certificate (ee b)).formula
    correct := by
      intro v
      classical
      simpa [e55,e48,e54,e53,e51,e49,e50,e52,ee,t2,t0,t1,t8,t58,t9,t10,t45,e9,t28,literalLt_order,literalLe_order] using
        (ZF209.MM0ModelPeano.psetAntecedent_certificate (ee b)).correct v
  }
  let stepCertificate (b : M) : ZF209.MM0ModelPeano.FormulaCertificate (ee b) 1 (fun v => e150 (v 0) b) := {
    formula := ((predicate.prependParameter a1).prependParameter b).psetInduction.formula
    correct := by
      intro v
      classical
      simpa [e150,e13,e10,e11,e6,e5,e7,e3,e1,ee,e9,t28,t17,t3,t2,t0,t1,t8,t9,t15,t16,literalPset_beta,literalLt_order,iff_iff_implies_and_implies] using
        ((predicate.prependParameter a1).prependParameter b).psetInduction.correct v
  }
  have v0 := fun z0 : M => p8 (e0 z0)
  have v1 := fun z0 : M => fun z1 : M => p890 (M := M) (e0 z0) z1 z0 (a1) (v0 z0)
  have v2 := fun z0 : M => fun z1 : M => p200 (e0 z0) (e1 z0 z1) (e2 z1) (a3 z1) (v1 z0 z1)
  have v3 := fun z0 : M => p584 (M := M) (e0 z0) (fun w1 : M => (e3 z0 w1)) (fun w1 : M => (e4 w1)) ((fun w1 : M => v2 z0 w1))
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p581 (M := M) (e0 z0) (e6 z1 z2) (e7 z0) (e8) (v3 z0)
  have v5 := fun z0 : M => fun z1 : M => fun z2 : M => p201 (e0 z0) (e10 z2) (e11 z0 z1 z2) (e12 z1 z2) (v4 z0 z1 z2)
  have v6 := fun z0 : M => fun z1 : M => p379 (M := M) (e0 z0) (fun w1 : M => (e13 z0 z1 w1)) (fun w1 : M => (e14 z1 w1)) ((fun w1 : M => v5 z0 z1 w1))
  have v7 := fun z0 : M => p8 (e15 z0)
  have v8 := fun z0 : M => fun z1 : M => p890 (M := M) (e15 z0) z1 z0 (e9) (v7 z0)
  have v9 := fun z0 : M => fun z1 : M => p200 (e15 z0) (e1 z0 z1) (e16 z1) (a3 z1) (v8 z0 z1)
  have v10 := fun z0 : M => p584 (M := M) (e15 z0) (fun w1 : M => (e3 z0 w1)) (fun w1 : M => (e17 w1)) ((fun w1 : M => v9 z0 w1))
  have v11 := fun z0 : M => fun z1 : M => fun z2 : M => p581 (M := M) (e15 z0) (e6 z1 z2) (e7 z0) (e18) (v10 z0)
  have v12 := fun z0 : M => fun z1 : M => fun z2 : M => p201 (e15 z0) (e10 z2) (e11 z0 z1 z2) (e19 z1 z2) (v11 z0 z1 z2)
  have v13 := fun z0 : M => fun z1 : M => p379 (M := M) (e15 z0) (fun w1 : M => (e13 z0 z1 w1)) (fun w1 : M => (e20 z1 w1)) ((fun w1 : M => v12 z0 z1 w1))
  have v14 := fun z0 : M => fun z1 : M => p8 (e21 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (M := M) (e21 z0 z1) z2 z0 z1 (v14 z0 z1)
  have v16 := fun z0 : M => fun z1 : M => fun z2 : M => p200 (e21 z0 z1) (e1 z0 z2) (e22 z1 z2) (a3 z2) (v15 z0 z1 z2)
  have v17 := fun z0 : M => fun z1 : M => p584 (M := M) (e21 z0 z1) (fun w1 : M => (e3 z0 w1)) (fun w1 : M => (e23 z1 w1)) ((fun w1 : M => v16 z0 z1 w1))
  have v18 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p581 (M := M) (e21 z0 z3) (e6 z1 z2) (e7 z0) (e24 z3) (v17 z0 z3)
  have v19 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p201 (e21 z0 z3) (e10 z2) (e11 z0 z1 z2) (e25 z1 z2 z3) (v18 z0 z1 z2 z3)
  have v20 := fun z0 : M => fun z1 : M => fun z2 : M => p379 (M := M) (e21 z0 z2) (fun w1 : M => (e13 z0 z1 w1)) (fun w1 : M => (e26 z1 w1 z2)) ((fun w1 : M => v19 z0 z1 w1 z2))
  have v21 := fun z0 : M => fun z1 : M => p8 (e28 z0 z1)
  have v22 := fun z0 : M => fun z1 : M => fun z2 : M => p890 (M := M) (e28 z0 z1) z2 z0 (e27 z1) (v21 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => fun z2 : M => p200 (e28 z0 z1) (e1 z0 z2) (e29 z1 z2) (a3 z2) (v22 z0 z1 z2)
  have v24 := fun z0 : M => fun z1 : M => p584 (M := M) (e28 z0 z1) (fun w1 : M => (e3 z0 w1)) (fun w1 : M => (e30 z1 w1)) ((fun w1 : M => v23 z0 z1 w1))
  have v25 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p581 (M := M) (e28 z0 z3) (e6 z1 z2) (e7 z0) (e31 z3) (v24 z0 z3)
  have v26 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p201 (e28 z0 z3) (e10 z2) (e11 z0 z1 z2) (e32 z1 z2 z3) (v25 z0 z1 z2 z3)
  have v27 := fun z0 : M => fun z1 : M => fun z2 : M => p379 (M := M) (e28 z0 z2) (fun w1 : M => (e13 z0 z1 w1)) (fun w1 : M => (e33 z1 w1 z2)) ((fun w1 : M => v26 z0 z1 w1 z2))
  have v28 := fun z0 : M => p891 (M := M) (e9) z0 (e34)
  have v29 := fun z0 : M => fun z1 : M => p1248 (M := M) z0 z1 (e34)
  have v30 := fun z0 : M => fun z1 : M => p1884 (M := M) (e35 z1) (e5 z0 z1) (e36 z0) (v29 z0 z1)
  have v31 := fun z0 : M => fun z1 : M => p579 (M := M) (e35 z1) (e6 z0 z1) (e37 z0) (e18) (v30 z0 z1)
  have v32 := fun z0 : M => fun z1 : M => p196 (e35 z1) (e10 z1) (e38) (e19 z0 z1) (e39 z0) (v28 z1) (v31 z0 z1)
  have v33 := fun z0 : M => p445 (M := M) (e34) (fun w0 : M => (e20 z0 w0)) (e40 z0) ((fun w0 : M => v32 z0 w0))
  have v34 := fun z0 : M => p57 (e38) (e39 z0)
  have v35 := p918 (M := M)
  have v36 := fun z0 : M => b3 (e38) (e41 z0) (v34 z0) (v35)
  have v37 := fun z0 : M => fun z1 : M => p141 (e42 z0 z1) (e17 z1)
  have v38 := fun z0 : M => fun z1 : M => p1887 (M := M) z0 z1
  have v39 := fun z0 : M => fun z1 : M => b3 (e43 z0 z1) (e46 z0 z1) (v37 z0 z1) (v38 z0 z1)
  have v40 := fun z0 : M => p53 (e16 z0) (a3 z0)
  have v41 := fun z0 : M => p904 (M := M) z0
  have v42 := fun z0 : M => p48 (e16 z0) (e17 z0) (v40 z0) (v41 z0)
  have v43 := fun z0 : M => fun z1 : M => b3 (e44 z1) (e45 z0 z1) (v39 z0 z1) (v42 z1)
  have v44 := fun z0 : M => p692 (M := M) (e37 z0) (fun w1 : M => (e17 w1)) ((fun w1 : M => v43 z0 w1))
  have v45 := fun z0 : M => b3 (e39 z0) (e40 z0) (v36 z0) (v44 z0)
  have v46 := fun z0 : M => b3 (e40 z0) (e47 z0) (v33 z0) (v45 z0)
  have v47 := fun z0 : M => p4 (e55 z0) (e47 z0) (v46 z0)
  have v48 := fun z0 : M => fun z1 : M => p891 (M := M) (e9) z0 z1
  have v49 := fun z0 : M => fun z1 : M => fun z2 : M => p1248 (M := M) z0 z1 z2
  have v50 := fun z0 : M => fun z1 : M => fun z2 : M => p1884 (M := M) (e56 z1 z2) (e5 z0 z1) (e57 z0 z2) (v49 z0 z1 z2)
  have v51 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p579 (M := M) (e56 z1 z3) (e6 z0 z1) (e58 z0 z3) (e31 z2) (v50 z0 z1 z3)
  have v52 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p196 (e56 z1 z3) (e10 z1) (e59 z3) (e32 z0 z1 z2) (e60 z0 z2 z3) (v48 z1 z3) (v51 z0 z1 z2 z3)
  have v53 := fun z0 : M => fun z1 : M => p483 (M := M) (fun w0 : M => (e33 z0 w0 z1)) (fun w1 : M => (e61 z0 z1 w1)) ((fun w0 : M => (fun w1 : M => v52 z0 w0 z1 w1)))
  have v54 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p891 (M := M) (e9) z3 (e64 z0 z1 z2)
  have v55 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p1248 (M := M) z0 z3 (e64 z0 z1 z2)
  have v56 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p1884 (M := M) (e65 z0 z1 z2 z3) (e57 z0 z3) (e66 z0 z1 z2) (v55 z0 z1 z2 z3)
  have v57 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p579 (M := M) (e65 z0 z1 z2 z3) (e58 z0 z3) (e67 z0 z1 z2) (e31 z2) (v56 z0 z1 z2 z3)
  have v58 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p196 (e65 z0 z1 z2 z3) (e59 z3) (e68 z0 z1 z2) (e60 z0 z2 z3) (e69 z0 z1 z2) (v54 z0 z1 z2 z3) (v57 z0 z1 z2 z3)
  have v59 := fun z0 : M => fun z1 : M => fun z2 : M => p445 (M := M) (e64 z0 z1 z2) (fun w0 : M => (e61 z0 z2 w0)) (e70 z0 z1 z2) ((fun w0 : M => v58 z0 z1 z2 w0))
  have v60 := fun z0 : M => fun z1 : M => fun z2 : M => p960 (M := M) z1 (e63 z0 z2)
  have v61 := fun z0 : M => fun z1 : M => fun z2 : M => p66 (e74 z0 z2) (e10 z1) (e25 z0 z1 z2)
  have v62 := fun z0 : M => fun z1 : M => p905 (M := M) (e62 z0 z1)
  have v63 := fun z0 : M => fun z1 : M => fun z2 : M => p4 (e75 z0 z1 z2) (e76 z0 z2) (v62 z0 z2)
  have v64 := fun z0 : M => fun z1 : M => fun z2 : M => p58 (e75 z0 z1 z2) (e10 z1) (e76 z0 z2) (v61 z0 z1 z2) (v63 z0 z1 z2)
  have v65 := fun z0 : M => fun z1 : M => fun z2 : M => p154 (e75 z0 z1 z2) (e77 z0 z1 z2) (e68 z0 z1 z2) (v60 z0 z1 z2) (v64 z0 z1 z2)
  have v66 := fun z0 : M => fun z1 : M => p149 (e78 z0 z1) (e79 z0 z1) (e82 z0 z1)
  have v67 := fun z0 : M => fun z1 : M => b552 (M := M) z1 (fun w1 : M => (e30 z0 w1))
  have v68 := fun z0 : M => fun z1 : M => b3 (e83 z0 z1) (e86 z0 z1) (v66 z0 z1) (v67 z0 z1)
  have v69 := fun z0 : M => fun z1 : M => p405 (M := M) (e80 z0 z1)
  have v70 := fun z0 : M => p518 (M := M) z0 (fun w0 : M => (a3 w0))
  have v71 := fun z0 : M => fun z1 : M => p413 (M := M) (fun w0 : M => (e80 z0 z1)) (fun w0 : M => (e81 z1)) (v69 z0 z1) (v70 z1)
  have v72 := fun z0 : M => fun z1 : M => fun z2 : M => p889 (M := M) z2 z1 (e27 z0)
  have v73 := fun z0 : M => fun z1 : M => p516 (M := M) z0 (fun w0 : M => (a3 w0)) z1
  have v74 := fun z0 : M => fun z1 : M => fun z2 : M => p196 (e87 z1 z2) (e29 z0 z2) (e80 z0 z1) (a3 z2) (e81 z1) (v72 z0 z1 z2) (v73 z1 z2)
  have v75 := fun z0 : M => fun z1 : M => p526 (M := M) z1 (fun w0 : M => (e30 z0 w0)) (fun w0 : M => (e82 z0 z1)) (v71 z0 z1) ((fun w0 : M => v74 z0 z1 w0)) 0
  have v76 := fun z0 : M => fun z1 : M => b3 (e84 z0 z1) (e85 z0 z1) (v68 z0 z1) (v75 z0 z1)
  have v77 := fun z0 : M => fun z1 : M => fun z2 : M => p75 (e55 z0) (e71 z2) (e73 z2) (e26 z0 z1 z2)
  have v78 := fun z0 : M => fun z1 : M => fun z2 : M => p59 (e75 z0 z1 z2) (e48 z0) (e54 z0) (v77 z0 z1 z2)
  have v79 := fun z0 : M => fun z1 : M => p891 (M := M) (e9) z1 z0
  have v80 := fun z0 : M => fun z1 : M => fun z2 : M => p853 (M := M) z2 z1 z0
  have v81 := fun z0 : M => fun z1 : M => fun z2 : M => p196 (e88 z1 z2) (e49 z2) (e89 z1) (e90 z0 z2) (e91 z0 z1) (v79 z1 z2) (v80 z0 z1 z2)
  have v82 := fun z0 : M => fun z1 : M => fun z2 : M => p1121 (M := M) z2 z1 z0
  have v83 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p188 (e88 z2 z3) (e92 z1 z3) (e93 z1 z2) (e52 z0 z3) (e94 z0 z2) (v81 z1 z2 z3) (v82 z0 z2 z3)
  have v84 := fun z0 : M => fun z1 : M => p481 (M := M) (fun w0 : M => (e95 z0 z1 w0)) (fun w1 : M => (e96 z0 z1 w1)) ((fun w0 : M => (fun w1 : M => v83 z0 z1 w1 w0)))
  have v85 := fun z0 : M => fun z1 : M => fun z2 : M => p60 (e75 z0 z1 z2) (e48 z0) (e54 z0) (v77 z0 z1 z2)
  have v86 := fun z0 : M => p873 (M := M) z0 (e27 z0) (a1)
  have v87 := fun z0 : M => p867 (M := M) z0
  have v88 := fun z0 : M => b3 (e97 z0) (e100 z0) (v86 z0) (v87 z0)
  have v89 := fun z0 : M => fun z1 : M => fun z2 : M => p74 (e55 z0) (e71 z2) (e73 z2) (e26 z0 z1 z2)
  have v90 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e101 z0 z1 z2)))) := (show (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e101 z0 z1 z2)))) from v89)
  have v91 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e75 z0 z1 z2) (e98 z2) (e99 z2) (v88 z2) (v90 z0 z1 z2)
  have v92 := fun z0 : M => fun z1 : M => p873 (M := M) z1 z0 (a1)
  have v93 := fun z0 : M => fun z1 : M => p23 (e90 z0 z1) (e99 z0) (e50 z1) (v92 z0 z1)
  have v94 := fun z0 : M => fun z1 : M => p91 (e99 z0) (e49 z1) (e90 z0 z1) (e50 z1) (v93 z0 z1)
  have v95 := fun z0 : M => fun z1 : M => fun z2 : M => p30 (e99 z1) (e92 z1 z2) (e51 z2) (e52 z0 z2) (v94 z1 z2)
  have v96 := fun z0 : M => fun z1 : M => p368 (M := M) (e99 z1) (fun w0 : M => (e53 z0 w0)) (fun w0 : M => (e95 z0 z1 w0)) ((fun w0 : M => v95 z0 z1 w0))
  have v97 := fun z0 : M => fun z1 : M => fun z2 : M => p11 (e75 z0 z1 z2) (e99 z2) (e103 z0 z2) (v91 z0 z1 z2) (v96 z0 z2)
  have v98 := fun z0 : M => fun z1 : M => fun z2 : M => p6 (e75 z0 z1 z2) (e54 z0) (e102 z0 z2) (v85 z0 z1 z2) (v97 z0 z1 z2)
  have v99 := fun z0 : M => fun z1 : M => fun z2 : M => p153 (e75 z0 z1 z2) (e102 z0 z2) (e104 z0 z2) (v84 z0 z2) (v98 z0 z1 z2)
  have v100 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p1890 (M := M) (e75 z0 z1 z2) z3 z0 z2 z1 (v78 z0 z1 z2) (v61 z0 z1 z2) (v99 z0 z1 z2)
  have v101 := fun z0 : M => fun z1 : M => p149 (e105 z0 z1) (e106 z0 z1) (e108 z0 z1)
  have v102 := fun z0 : M => fun z1 : M => b552 (M := M) z1 (fun w1 : M => (e23 z0 w1))
  have v103 := fun z0 : M => fun z1 : M => b3 (e109 z0 z1) (e112 z0 z1) (v101 z0 z1) (v102 z0 z1)
  have v104 := fun z0 : M => fun z1 : M => p405 (M := M) (e107 z0 z1)
  have v105 := fun z0 : M => fun z1 : M => p413 (M := M) (fun w0 : M => (e107 z0 z1)) (fun w0 : M => (e81 z1)) (v104 z0 z1) (v70 z1)
  have v106 := fun z0 : M => fun z1 : M => fun z2 : M => p889 (M := M) z2 z1 z0
  have v107 := fun z0 : M => fun z1 : M => fun z2 : M => p196 (e87 z1 z2) (e22 z0 z2) (e107 z0 z1) (a3 z2) (e81 z1) (v106 z0 z1 z2) (v73 z1 z2)
  have v108 := fun z0 : M => fun z1 : M => p526 (M := M) z1 (fun w0 : M => (e23 z0 w0)) (fun w0 : M => (e108 z0 z1)) (v105 z0 z1) ((fun w0 : M => v107 z0 z1 w0)) 0
  have v109 := fun z0 : M => fun z1 : M => b3 (e110 z0 z1) (e111 z0 z1) (v103 z0 z1) (v108 z0 z1)
  have v110 := fun z0 : M => fun z1 : M => fun z2 : M => p67 (e74 z0 z2) (e10 z1) (e25 z0 z1 z2)
  have v111 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p575 (M := M) (e75 z0 z1 z2) z3 (e6 z0 z1) (e24 z2) (v110 z0 z1 z2)
  have v112 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p159 (e75 z0 z1 z2) (e113 z0 z1 z3) (e105 z2 z3) (e108 z2 z3) (v109 z2 z3) (v111 z0 z1 z2 z3)
  have v113 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p245 (e75 z0 z1 z2) (e113 z0 z1 z3) (e108 z2 z3) (e114 z2 z3) (v112 z0 z1 z2 z3)
  have v114 := fun z0 : M => fun z1 : M => p149 (e82 z0 z1) (e116 z0 z1) (e118 z0 z1)
  have v115 := fun z0 : M => fun z1 : M => p151 (e80 z0 z1) (e119 z0 z1) (e115 z0 z1)
  have v116 := fun z0 : M => fun z1 : M => p910 (M := M) z1 z0
  have v117 := fun z0 : M => fun z1 : M => b3 (e120 z0 z1) (e123 z0 z1) (v115 z0 z1) (v116 z0 z1)
  have v118 := fun z0 : M => fun z1 : M => p926 (M := M) z1 z0
  have v119 := fun z0 : M => fun z1 : M => b3 (e121 z0 z1) (e122 z0 z1) (v117 z0 z1) (v118 z0 z1)
  have v120 := fun z0 : M => fun z1 : M => p203 (e80 z0 z1) (e115 z0 z1) (e81 z1) (v119 z0 z1)
  have v121 := fun z0 : M => fun z1 : M => b3 (e124 z0 z1) (e127 z0 z1) (v114 z0 z1) (v120 z0 z1)
  have v122 := fun z0 : M => fun z1 : M => p149 (e116 z0 z1) (e129 z0 z1) (e118 z0 z1)
  have v123 := fun z0 : M => fun z1 : M => p278 (e107 z0 z1) (e114 z0 z1) (e81 z1)
  have v124 := fun z0 : M => fun z1 : M => b3 (e130 z0 z1) (e132 z0 z1) (v122 z0 z1) (v123 z0 z1)
  have v125 := fun z0 : M => fun z1 : M => p205 (e114 z0 z1) (e81 z1) (e73 z0)
  have v126 := fun z0 : M => fun z1 : M => p520 (M := M) (fun w0 : M => z1) (fun w0 : M => z0) (fun w0 : M => (a3 w0)) 0
  have v127 := fun z0 : M => fun z1 : M => b3 (e134 z0 z1) (e135 z0 z1) (v125 z0 z1) (v126 z0 z1)
  have v128 := fun z0 : M => fun z1 : M => p263 (e108 z0 z1) (e128 z0 z1) (e117 z0 z1) (v127 z0 z1)
  have v129 := fun z0 : M => fun z1 : M => b3 (e131 z0 z1) (e125 z0 z1) (v124 z0 z1) (v128 z0 z1)
  have v130 := fun z0 : M => fun z1 : M => b3 (e125 z0 z1) (e126 z0 z1) (v121 z0 z1) (v129 z0 z1)
  have v131 := fun z0 : M => fun z1 : M => p182 (e114 z0 z1) (e73 z0)
  have v132 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (e72 z0 z2) (e73 z2) (e26 z0 z1 z2)
  have v133 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p10 (e75 z0 z1 z2) (e73 z2) (e136 z2 z3) (v131 z2 z3) (v132 z0 z1 z2)
  have v134 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p247 (e75 z0 z1 z2) (e108 z2 z3) (e117 z2 z3) (e114 z2 z3) (v133 z0 z1 z2 z3)
  have v135 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p157 (e75 z0 z1 z2) (e82 z2 z3) (e118 z2 z3) (e137 z2 z3) (v130 z2 z3) (v134 z0 z1 z2 z3)
  have v136 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p148 (e75 z0 z1 z2) (e138 z0 z1 z2 z3) (e137 z2 z3) (e82 z2 z3) (v113 z0 z1 z2 z3) (v135 z0 z1 z2 z3)
  have v137 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p145 (e75 z0 z1 z2) (e139 z0 z1 z2 z3) (e138 z0 z1 z2 z3) (e82 z2 z3) (v100 z0 z1 z2 z3) (v136 z0 z1 z2 z3)
  have v138 := fun z0 : M => fun z1 : M => fun z2 : M => fun z3 : M => p160 (e75 z0 z1 z2) (e139 z0 z1 z2 z3) (e82 z2 z3) (e78 z2 z3) (v76 z2 z3) (v137 z0 z1 z2 z3)
  have v139 := fun z0 : M => fun z1 : M => fun z2 : M => p587 (M := M) (e67 z0 z1 z2) (e31 z2) (e75 z0 z1 z2) ((fun w3 : M => v138 z0 z1 z2 w3))
  have v140 := fun z0 : M => fun z1 : M => fun z2 : M => p58 (e75 z0 z1 z2) (e68 z0 z1 z2) (e69 z0 z1 z2) (v65 z0 z1 z2) (v139 z0 z1 z2)
  have v141 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e75 z0 z1 z2) (e70 z0 z1 z2) (e140 z0 z2) (v59 z0 z1 z2) (v140 z0 z1 z2)
  have v142 := fun z0 : M => fun z1 : M => p425 (M := M) (e74 z0 z1) (fun w0 : M => (e26 z0 w0 z1)) (e140 z0 z1) ((fun w0 : M => v141 z0 w0 z1))
  have v143 := fun z0 : M => fun z1 : M => p164 (e74 z0 z1) (e141 z0 z1) (e140 z0 z1) (e142 z0 z1) (v53 z0 z1) (v142 z0 z1)
  have v144 := fun z0 : M => fun z1 : M => p290 (e108 z0 z1) (e117 z0 z1)
  have v145 := fun z0 : M => fun z1 : M => p40 (e117 z0 z1) (e73 z0)
  have v146 := fun z0 : M => fun z1 : M => p54 (e114 z0 z1) (e73 z0)
  have v147 := fun z0 : M => fun z1 : M => b3 (e143 z0 z1) (e146 z0 z1) (v145 z0 z1) (v146 z0 z1)
  have v148 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e72 z0 z1) (e144 z1) (e145 z1 z2) (v147 z1 z2)
  have v149 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e147 z0 z1) (e145 z1 z2) (e148 z1 z2) (v144 z1 z2) (v148 z0 z1 z2)
  have v150 := fun z0 : M => fun z1 : M => fun z2 : M => p157 (e147 z0 z1) (e82 z1 z2) (e118 z1 z2) (e108 z1 z2) (v130 z1 z2) (v149 z0 z1 z2)
  have v151 := fun z0 : M => fun z1 : M => fun z2 : M => p160 (e147 z0 z1) (e82 z1 z2) (e108 z1 z2) (e105 z1 z2) (v109 z1 z2) (v150 z0 z1 z2)
  have v152 := fun z0 : M => fun z1 : M => fun z2 : M => p157 (e147 z0 z1) (e78 z1 z2) (e82 z1 z2) (e105 z1 z2) (v76 z1 z2) (v151 z0 z1 z2)
  have v153 := fun z0 : M => fun z1 : M => p587 (M := M) (e31 z1) (e24 z1) (e147 z0 z1) ((fun w3 : M => v152 z0 z1 w3))
  have v154 := fun z0 : M => fun z1 : M => fun z2 : M => p581 (M := M) (e147 z0 z2) (e6 z0 z1) (e31 z2) (e24 z2) (v153 z0 z2)
  have v155 := fun z0 : M => fun z1 : M => fun z2 : M => p201 (e147 z0 z2) (e10 z1) (e32 z0 z1 z2) (e25 z0 z1 z2) (v154 z0 z1 z2)
  have v156 := fun z0 : M => fun z1 : M => p379 (M := M) (e147 z0 z1) (fun w1 : M => (e33 z0 w1 z1)) (fun w1 : M => (e26 z0 w1 z1)) ((fun w1 : M => v155 z0 w1 z1))
  have v157 := fun z0 : M => fun z1 : M => p110 (e147 z0 z1) (e142 z0 z1) (e141 z0 z1) (v156 z0 z1)
  have v158 := fun z0 : M => fun z1 : M => p99 (e72 z0 z1) (e73 z1) (e149 z0 z1) (v143 z0 z1) (v157 z0 z1)
  have v159 := fun z0 : M => fun z1 : M => p83 (e72 z0 z1) (e141 z0 z1) (e142 z0 z1) (v158 z0 z1)
  have v160 := fun z0 : M => p967 (M := M) (ee z0) (e55 z0) (a1) (fun w1 : M => (e150 w1 z0)) (fun w2 : M => (e47 z0)) (fun w2 : M => (e151 z0)) (fun w2 : M => (e141 z0 w2)) (fun w2 : M => (e142 z0 w2)) (anteCertificate z0) (stepCertificate z0) ((fun w1 : M => (fun w2 : M => v6 w1 z0))) ((fun w1 : M => (fun w2 : M => v13 w1 z0))) ((fun w1 : M => (fun w2 : M => v20 w1 z0 w2))) ((fun w1 : M => (fun w2 : M => v27 w1 z0 w2))) ((fun w2 : M => v47 z0)) ((fun w2 : M => v159 z0 w2)) 0
  have v161 := fun z0 : M => fun z1 : M => fun z2 : M => p1885 (M := M) z2 (e5 z0 z1)
  have v162 := fun z0 : M => fun z1 : M => fun z2 : M => p63 (e152 z0 z1) (e153 z0 z1 z2) (e155 z0 z1 z2) (v161 z0 z1 z2)
  have v163 := fun z0 : M => fun z1 : M => p67 (e55 z0) (e10 z1) (e12 z0 z1)
  have v164 := fun z0 : M => fun z1 : M => fun z2 : M => p62 (e152 z0 z1) (e153 z0 z1 z2) (e12 z0 z1) (v163 z0 z1)
  have v165 := fun z0 : M => fun z1 : M => fun z2 : M => p564 (M := M) (e154 z2) (e6 z0 z1) (e8) (e156 z0 z1 z2) (v162 z0 z1 z2) (v164 z0 z1 z2)
  have v166 := fun z0 : M => fun z1 : M => p442 (M := M) (e152 z0 z1) (e5 z0 z1) (fun w0 : M => (e157 w0)) ((fun w0 : M => v165 z0 z1 w0))
  have v167 := fun z0 : M => p425 (M := M) (e55 z0) (fun w0 : M => (e14 z0 w0)) (e158) ((fun w0 : M => v166 z0 w0))
  have v168 := fun z0 : M => p6 (e55 z0) (e151 z0) (e158) (v160 z0) (v167 z0)
  have v169 := p339 (M := M) (fun w0 : M => (e55 w0)) (e158) ((fun w0 : M => v168 w0))
  have v170 := p1891 (M := M) (a1)
  have v171 := b3 (e159) (e158) (v169) (v170)
  exact v171

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelRestrictedGraphCertificate (from ProofSources/ModelRestrictedGraphCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma literalRestrictedGraph_iff (P : M → Prop) (F : M → M) (z : M) :
 t81 (t82 F) P z ↔ ∃x,P x ∧ z=t63 x (F x) := by
 classical
 simp [t81,t19,t75,t74,t22,t25,t14,t15,t16,t2,t0,t1,t6,t82,t9,t8,t10]
 constructor
 · rintro ⟨⟨x,hx⟩,hp⟩
   refine ⟨x,?_,hx⟩
   have hx0 := p1277 x (F x)
   change t64 (t63 x (F x))=x at hx0
   simpa [hx,hx0] using hp
 · rintro ⟨x,hp,rfl⟩
   refine ⟨⟨x,rfl⟩,?_⟩
   have hx0 := p1277 x (F x)
   change t64 (t63 x (F x))=x at hx0
   simpa [hx0] using hp

def restrictedGraphFormula (p : ArithmeticSemiformula Nat 1)
 (g : ArithmeticSemiformula Nat 2) : ArithmeticSemiformula Nat 1 :=
 ∃¹ (selectUnary 0 p ⋏ (Rew.bind (L := ℒₒᵣ) ![#1,#0] Semiterm.fvar ▹ pairedFunctionFormula g))

def literalRestrictedGraph_certificate {e : Nat → M} {P : M → Prop} {F : M → M}
 (p : FormulaCertificate e 1 (fun v => P (v 0)))
 (g : FunctionGraphCertificate e 1 (fun v => F (v 0))) :
 FormulaCertificate e 1 (fun v => t81 (t82 F) P (v 0)) where
 formula := restrictedGraphFormula p.formula g.formula
 correct := by
   intro v
   rw [literalRestrictedGraph_iff]
   simp only [restrictedGraphFormula]
   simp [selectUnary_eval,Semiformula.eval_rew,Function.comp_def,←p.correct]
   have hm (w : Fin 2 → M) : (fun i => Semiterm.val w e (![#1,#0] i : ArithmeticSemiterm Nat 2)) = ![w 1,w 0] := by
     funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
   simp only [hm]
   change (∃x,P x ∧ v 0=t63 x (F x)) ↔ ∃x,P x ∧ (pairedFunctionFormula g.formula).Eval ![v 0,x] e
   have hg (y x : M) : g.formula.Eval ![y,x] e ↔ y=F x := g.correct ![x] y
   simp only [pairedFunctionFormula_eval,hg]
   simp
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1894 (from ProofSources/ModelReplay1894.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1893 expset
theorem p1893 (e : Nat → M) (a0 : (M → Prop)) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a0 (v 0))) : (t3 (t49 (M := M) (a0)) (t9 (M := M) (fun x1_0 : M => (t17 (M := M) (t109 (M := M) x1_0) (a0))))) := by
  let e0 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e1 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e2 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u1 u0)
  let e3 (u0 : M) : Prop := (t16 (M := M) u0 (a0))
  let e4 (u0 : M) (u1 : M) : Prop := (t48 (M := M) u1 u0)
  let e5 (u0 : M) (u1 : M) : Prop := (t0 (e3 u1) (e4 u0 u1))
  let e6 (u0 : M) (u1 : M) : Prop := (t0 (e0 u1) (e1 u0 u1))
  let e7 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e5 u0 x0_0)))
  let e8 (u0 : M) (u1 : M) : Prop := (t2 (e1 u0 u1) (e0 u1))
  let e9 (u0 : M) (u1 : M) : Prop := (t3 (e8 u0 u1) (e0 u1))
  let e10 (u0 : M) : (M → Prop) := (t109 (M := M) u0)
  let e11 (u0 : M) : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (e8 u0 x0_0)))
  let e12 (u0 : M) (u1 : M) : Prop := (t17 (M := M) (e10 u1) (e11 u0))
  let e13 (u0 : M) : Prop := (t17 (M := M) (e10 u0) (a0))
  let e14 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e12 u0 x0_0)))
  let e15  : Prop := (t9 (M := M) (fun x0_0 : M => (e13 x0_0)))
  let e16 (u0 : M) : M := (t64 (M := M) u0)
  let e17 (u0 : M) : M := (t29 (M := M) u0)
  let e18 (u0 : M) (u1 : M) : M := (t45 (M := M) (e16 u1) (e17 u0))
  let e19 (u0 : M) (u1 : M) : M := (t29 (M := M) (e18 u0 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t47 (M := M) (e17 u0) (e18 u0 u1))
  let e21 (u0 : M) (u1 : M) : Prop := (t47 (M := M) (e18 u0 u1) (e19 u0 u1))
  let e22 (u0 : M) (u1 : M) : Prop := (t47 (M := M) (e17 u0) (e19 u0 u1))
  let e23  : M := (t30 (M := M))
  let e24 (u0 : M) : M := (t45 (M := M) (e23) (e17 u0))
  let e25 (u0 : M) : Prop := (t10 (M := M) (e24 u0) (e17 u0))
  let e26 (u0 : M) (u1 : M) : Prop := (t47 (M := M) (e24 u0) (e18 u0 u1))
  let e27 (u0 : M) (u1 : M) : Prop := (t3 (e26 u0 u1) (e20 u0 u1))
  let e28 (u0 : M) : Prop := (t47 (M := M) (e23) (e16 u0))
  let e29  : M := (t28 (M := M))
  let e30 (u0 : M) : M := (t65 (M := M) u0)
  let e31 (u0 : M) : Prop := (t48 (M := M) (e29) (e30 u0))
  let e32 (u0 : M) : Prop := (t48 (M := M) (e29) u0)
  let e33 (u0 : M) (u1 : M) : Prop := (t47 (M := M) u0 u1)
  let e34 (u0 : M) (u1 : M) : Prop := (t2 (e32 u0) (e33 u0 u1))
  let e35 (u0 : M) (u1 : M) : Prop := (t58 (M := M) u0 (e16 u1))
  let e36 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e34 u0 u1) (e35 u0 u2))
  let e37 (u0 : M) (u1 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e36 x0_0 u0 u1)))
  let e38 (u0 : M) (u1 : M) : Prop := (t58 (M := M) (e19 u0 u1) (e30 u1))
  let e39 (u0 : M) : M := (t63 (M := M) (e16 u0) (e30 u0))
  let e40 (u0 : M) : Prop := (t10 (M := M) (e39 u0) u0)
  let e41 (u0 : M) : (M → Prop) := (t109 (M := M) (e39 u0))
  let e42 (u0 : M) : Prop := (t17 (M := M) (e41 u0) (e10 u0))
  let e43 (u0 : M) (u1 : M) : Prop := (t10 (M := M) u0 (e30 u1))
  let e44 (u0 : M) (u1 : M) : Prop := (t2 (e13 u1) (e43 u0 u1))
  let e45 (u0 : M) (u1 : M) (u2 : M) : Prop := (t2 (e44 u0 u2) (e3 u1))
  let e46 (u0 : M) (u1 : M) : Prop := (t16 (M := M) u0 (e41 u1))
  let e47 (u0 : M) : Prop := (t48 (M := M) (e29) (e16 u0))
  let e48 (u0 : M) : Prop := (t2 (e47 u0) (e31 u0))
  let e49 (u0 : M) (u1 : M) : Prop := (t2 (e48 u1) (e37 u0 u1))
  let e50 (u0 : M) (u1 : M) : Prop := (t2 (e49 u0 u1) (e38 u0 u1))
  let e51 (u0 : M) : Prop := (t2 (e28 u0) (e31 u0))
  let e52 (u0 : M) (u1 : M) : Prop := (t2 (e51 u1) (e37 u0 u1))
  let e53 (u0 : M) (u1 : M) : Prop := (t2 (e52 u0 u1) (e38 u0 u1))
  let e54 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e45 u0 u1 u2) (e53 u1 u2))
  let e55 (u0 : M) : Prop := (t13 (M := M) (e30 u0) (e29))
  let e56 (u0 : M) (u1 : M) : Prop := (t47 (M := M) (e30 u1) u0)
  let e57 (u0 : M) (u1 : M) (u2 : M) : Prop := (t0 (e45 u0 u1 u2) (e4 u0 u1))
  let e58  : Prop := (t9 (M := M) (fun x0_0 : M => (e7 x0_0)))
  let e60  : Prop := (t3 ((show Prop from (t49 (M := M) (a0)))) (e15))
  have v0 := fun z0 : M => p1892 (M := M) e z0 (fun w2 : M => (e0 w2)) predicate
  have v1 := fun z0 : M => fun z1 : M => p180 (e1 z0 z1) (e0 z1)
  have v2 := fun z0 : M => fun z1 : M => p572 (M := M) (a0) z1 z0
  have v3 := fun z0 : M => fun z1 : M => fun z2 : M => p889 (M := M) z2 z1 z0
  have v4 := fun z0 : M => fun z1 : M => fun z2 : M => p188 (e2 z1 z2) (e3 z2) (e0 z1) (e4 z0 z2) (e1 z0 z1) (v2 z1 z2) (v3 z0 z1 z2)
  have v5 := fun z0 : M => fun z1 : M => p440 (M := M) z1 (fun w0 : M => (e5 z0 w0)) (e6 z0 z1) ((fun w0 : M => v4 z0 z1 w0))
  have v6 := fun z0 : M => fun z1 : M => p10 (e7 z0) (e6 z0 z1) (e9 z0 z1) (v1 z0 z1) (v5 z0 z1)
  have v7 := fun z0 : M => p693 (M := M) (a0) (e7 z0) (fun w2 : M => (e8 z0 w2)) ((fun w2 : M => v6 z0 w2))
  have v8 := fun z0 : M => fun z1 : M => p581 (M := M) (e7 z0) (e10 z1) (e11 z0) (a0) (v7 z0)
  have v9 := fun z0 : M => p379 (M := M) (e7 z0) (fun w1 : M => (e12 z0 w1)) (fun w1 : M => (e13 w1)) ((fun w1 : M => v8 z0 w1))
  have v10 := fun z0 : M => p121 (e7 z0) (e14 z0) (e15) (v0 z0) (v9 z0)
  have v11 := p339 (M := M) (fun w0 : M => (e7 w0)) (e15) ((fun w0 : M => v10 w0))
  have v12 := fun z0 : M => fun z1 : M => p867 (M := M) (e18 z0 z1)
  have v13 := fun z0 : M => fun z1 : M => p873 (M := M) (e17 z0) (e18 z0 z1) (e19 z0 z1)
  have v14 := fun z0 : M => fun z1 : M => p7 (e20 z0 z1) (e21 z0 z1) (e22 z0 z1) (v12 z0 z1) (v13 z0 z1)
  have v15 := fun z0 : M => fun z1 : M => p853 (M := M) (e24 z0) (e17 z0) (e18 z0 z1)
  have v16 := fun z0 : M => p829 (M := M) (e17 z0)
  have v17 := fun z0 : M => fun z1 : M => b3 (e25 z0) (e27 z0 z1) (v15 z0 z1) (v16 z0)
  have v18 := fun z0 : M => fun z1 : M => p883 (M := M) (e23) (e16 z1) (e17 z0)
  have v19 := fun z0 : M => fun z1 : M => p75 (e28 z1) (e31 z1) (e37 z0 z1) (e38 z0 z1)
  have v20 := fun z0 : M => fun z1 : M => p1886 (M := M) (e16 z1) z0 (e30 z1)
  have v21 := fun z0 : M => p1885 (M := M) (e39 z0) z0
  have v22 := fun z0 : M => p1279 (M := M) z0
  have v23 := fun z0 : M => b3 (e40 z0) (e42 z0) (v21 z0) (v22 z0)
  have v24 := fun z0 : M => fun z1 : M => fun z2 : M => p64 (e13 z2) (e43 z0 z2) (e3 z1)
  have v25 := fun z0 : M => fun z1 : M => fun z2 : M => p566 (M := M) (e41 z2) (e10 z2) (a0) (e45 z0 z1 z2) (v23 z2) (v24 z0 z1 z2)
  have v26 := fun z0 : M => fun z1 : M => fun z2 : M => p575 (M := M) (e45 z0 z1 z2) z1 (e41 z2) (a0) (v25 z0 z1 z2)
  have v27 := fun z0 : M => fun z1 : M => fun z2 : M => p54 (e44 z0 z2) (e3 z1)
  have v28 := fun z0 : M => fun z1 : M => fun z2 : M => p120 (e45 z0 z1 z2) (e3 z1) (e46 z1 z2) (v26 z0 z1 z2) (v27 z0 z1 z2)
  have v29 := fun z0 : M => fun z1 : M => fun z2 : M => p153 (e45 z0 z1 z2) (e46 z1 z2) (e50 z1 z2) (v20 z1 z2) (v28 z0 z1 z2)
  have v30 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e54 z0 z1 z2)))) := (show (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e54 z0 z1 z2)))) from v29)
  have v31 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e45 z0 z1 z2) (e53 z1 z2) (e28 z2) (v19 z1 z2) (v30 z0 z1 z2)
  have v32 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e45 z0 z1 z2) (e28 z2) (e26 z1 z2) (v18 z1 z2) (v31 z0 z1 z2)
  have v33 := fun z0 : M => fun z1 : M => fun z2 : M => p153 (e45 z0 z1 z2) (e26 z1 z2) (e20 z1 z2) (v17 z1 z2) (v32 z0 z1 z2)
  have v34 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e45 z0 z1 z2) (e20 z1 z2) (e22 z1 z2) (v14 z1 z2) (v33 z0 z1 z2)
  have v35 := fun z0 : M => p915 (M := M) (e29) (e30 z0)
  have v36 := fun z0 : M => fun z1 : M => p74 (e47 z1) (e31 z1) (e37 z0 z1) (e38 z0 z1)
  have v37 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e45 z0 z1 z2) (e50 z1 z2) (e31 z2) (v36 z1 z2) (v29 z0 z1 z2)
  have v38 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e45 z0 z1 z2) (e31 z2) (e55 z2) (v35 z2) (v37 z0 z1 z2)
  have v39 := fun z0 : M => fun z1 : M => fun z2 : M => p60 (e45 z0 z1 z2) (e49 z1 z2) (e38 z1 z2) (v29 z0 z1 z2)
  have v40 := fun z0 : M => fun z1 : M => fun z2 : M => p1139 (M := M) (e45 z0 z1 z2) (e19 z1 z2) (e30 z2) (v38 z0 z1 z2) (v39 z0 z1 z2)
  have v41 := fun z0 : M => fun z1 : M => p859 (M := M) z0 (e30 z1)
  have v42 := fun z0 : M => fun z1 : M => fun z2 : M => p65 (e13 z2) (e43 z0 z2) (e3 z1)
  have v43 := fun z0 : M => fun z1 : M => fun z2 : M => p10 (e45 z0 z1 z2) (e43 z0 z2) (e56 z0 z2) (v41 z0 z2) (v42 z0 z1 z2)
  have v44 := fun z0 : M => fun z1 : M => fun z2 : M => p872 (M := M) (e45 z0 z1 z2) (e19 z1 z2) (e30 z2) z0 (v40 z0 z1 z2) (v43 z0 z1 z2)
  have v45 := fun z0 : M => fun z1 : M => fun z2 : M => p872 (M := M) (e45 z0 z1 z2) (e17 z1) (e19 z1 z2) z0 (v34 z0 z1 z2) (v44 z0 z1 z2)
  have v46 : (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e57 z0 z1 z2)))) := (show (∀ z0 : M, (∀ z1 : M, (∀ z2 : M, (e57 z0 z1 z2)))) from v45)
  have v47 := fun z0 : M => fun z1 : M => p372 (M := M) (e44 z0 z1) (fun w0 : M => (e3 w0)) (fun w0 : M => (e4 z0 w0)) ((fun w0 : M => v46 z0 w0 z1))
  have v48 := fun z0 : M => p442 (M := M) (e13 z0) (e30 z0) (fun w0 : M => (e7 w0)) ((fun w0 : M => v47 w0 z0))
  have v49 := p339 (M := M) (fun w0 : M => (e13 w0)) (e58) ((fun w0 : M => v48 w0))
  have v50 := p112 (e58) (e15) (v11) (v49)
  have v51 : (e60) := (show (e60) from v50)
  exact v51
-- Actual MMB 1894 psetfn
theorem p1894 (e : Nat → M) (a2 : M → Prop) (a3 : M → M) (predicate : ZF209.MM0ModelPeano.FormulaCertificate e 1 (fun v => a2 (v 0))) (graph : ZF209.MM0ModelPeano.FunctionGraphCertificate e 1 (fun v => a3 (v 0))) : (t0 (t49 (M := M) (t15 (M := M) (fun x2_0 : M => (a2 x2_0)))) (t9 (M := M) (fun x1_0 : M => (t8 (M := M) (fun x2_0 : M => (t0 (a2 x2_0) (t10 (M := M) (t84 (M := M) (t109 (M := M) x1_0) x2_0) (a3 x2_0)))))))) := by
  let e0 (u0 : M) : M := (t43 (M := M) u0 (fun x0_1 : M => (a3 x0_1)))
  let e1  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (e0 x0_0)))
  let e2  : (M → Prop) := (t15 (M := M) (fun x0_0 : M => (a2 x0_0)))
  let e3  : (M → Prop) := (t81 (M := M) (e1) (e2))
  let e4  : Prop := (t49 (M := M) (e2))
  let e6 (u0 : M) : (M → Prop) := (t109 (M := M) u0)
  let e7 (u0 : M) : Prop := (t17 (M := M) (e6 u0) (e3))
  let e8  : Prop := (t9 (M := M) (fun x0_0 : M => (e7 x0_0)))
  let e9 (u0 : M) (u1 : M) : M := (t84 (M := M) (e6 u0) u1)
  let e10 (u0 : M) : M := (t84 (M := M) (e3) u0)
  let e11 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e9 u0 u1) (e10 u1))
  let e12 (u0 : M) : M := (t84 (M := M) (e1) u0)
  let e13  : (M → Prop) := (t82 (M := M) (fun x0_0 : M => (a3 x0_0)))
  let e14 (u0 : M) : M := (t84 (M := M) (e13) u0)
  let e16 (u0 : M) : Prop := (t10 (M := M) (e14 u0) (e12 u0))
  let e17 (u0 : M) : Prop := (t10 (M := M) (e14 u0) (a3 u0))
  let e18 (u0 : M) : Prop := (t10 (M := M) (e12 u0) (a3 u0))
  let e19 (u0 : M) : Prop := (t0 (e17 u0) (e18 u0))
  let e20 (u0 : M) : Prop := (t16 (M := M) u0 (e2))
  let e21 (u0 : M) : Prop := (t10 (M := M) (e10 u0) (e12 u0))
  let e22 (u0 : M) (u1 : M) : Prop := (t2 (e7 u0) (a2 u1))
  let e23 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e9 u0 u1) (a3 u1))
  let e24 (u0 : M) (u1 : M) : Prop := (t0 (a2 u1) (e23 u0 u1))
  let e25 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e24 u0 x0_0)))
  have v0 := p1893 (M := M) e (e3) (literalRestrictedGraph_certificate predicate (literalSubstitute_certificate graph))
  have v1 := p1449 (M := M) e (e2) (fun w1 : M => (e0 w1)) (literalSubstitute_certificate graph)
  have v2 := p153 (e4) ((show Prop from (t49 (M := M) (e3)))) (e8) (v0) (v1)
  have v3 := fun z0 : M => p673 (M := M) (e6 z0)
  have v4 := fun z0 : M => p775 (M := M) z0 (fun w0 : M => (a3 w0))
  have v5 := p1443 (M := M) (fun w0 : M => (fun w1 : M => (e0 w1))) ((fun w1 : M => v4 w1))
  have v6 := p684 (M := M) (fun w0 : M => (a2 w0))
  have v7 := p1422 (M := M) (fun w0 : M => (e1)) (fun w0 : M => (e2)) (v5) (v6)
  have v8 := fun z0 : M => p686 (M := M) (fun w0 : M => (e6 z0)) (fun w0 : M => (e3)) (v3 z0) (v7)
  have v9 := fun z0 : M => fun z1 : M => p1478 (M := M) (e6 z0) (e3) z1
  have v10 := fun z0 : M => fun z1 : M => p62 (e7 z0) (a2 z1) (e11 z0 z1) (v9 z0 z1)
  have v11 := fun z0 : M => p332 (M := M) (e12 z0) (e14 z0) (a3 z0)
  have v12 := fun z0 : M => p1478 (M := M) (e13) (e1) z0
  have v13 := p1446 (M := M) (fun w0 : M => (a3 w0))
  have v14 := fun z0 : M => b3 ((show Prop from (t17 (M := M) (e13) (e1)))) (e16 z0) (v12 z0) (v13)
  have v15 := fun z0 : M => b3 (e16 z0) (e19 z0) (v11 z0) (v14 z0)
  have v16 := fun z0 : M => p1493 (M := M) (fun w0 : M => (a3 w0)) z0
  have v17 := fun z0 : M => b3 (e17 z0) (e18 z0) (v15 z0) (v16 z0)
  have v18 := fun z0 : M => p598 (M := M) (fun w0 : M => (a2 w0)) z0
  have v19 := fun z0 : M => p1490 (M := M) (e2) (e1) z0
  have v20 := fun z0 : M => p156 (a2 z0) (e20 z0) (e21 z0) (v18 z0) (v19 z0)
  have v21 := fun z0 : M => fun z1 : M => p63 (e7 z0) (a2 z1) (e21 z1) (v20 z1)
  have v22 := fun z0 : M => fun z1 : M => p362 (M := M) (e22 z0 z1) (e10 z1) (e12 z1) (a3 z1) (v17 z1) (v21 z0 z1)
  have v23 := fun z0 : M => fun z1 : M => p357 (M := M) (e22 z0 z1) (e9 z0 z1) (e10 z1) (a3 z1) (v10 z0 z1) (v22 z0 z1)
  have v24 := fun z0 : M => fun z1 : M => p84 (e7 z0) (a2 z1) (e23 z0 z1) (v23 z0 z1)
  have v25 := fun z0 : M => p419 (M := M) (fun w0 : M => (e7 z0)) (fun w0 : M => (e24 z0 w0)) (v8 z0) ((fun w0 : M => v24 z0 w0)) 0
  have v26 := p377 (M := M) (fun w0 : M => (e7 w0)) (fun w0 : M => (e25 w0)) ((fun w0 : M => v25 w0))
  have v27 := p11 (e4) (e8) ((show Prop from (t9 (M := M) (fun x0_0 : M => (e25 x0_0))))) (v2) (v26)
  exact v27

end ZF209.MM0ModelReplay
end

section
/-! unit: ModelReplay1902 (from ProofSources/ModelReplay1902.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
-- Actual MMB 1895 receqd
theorem p1895 (a0 : Prop) (a1 : M) (a2 : M) (a3 : (M → Prop)) (a4 : (M → Prop)) (a5 : M) (a6 : M) (h0 : (t0 (a0) (t10 (M := M) (a1) (a2)))) (h1 : (t0 (a0) (t17 (M := M) (a3) (a4)))) (h2 : (t0 (a0) (t10 (M := M) (a5) (a6)))) : (t0 (a0) (t10 (M := M) (t110 (M := M) (a1) (a3) (a5)) (t110 (M := M) (a2) (a4) (a6)))) := by
  let e0 (u0 : M) : (M → Prop) := (t109 (M := M) u0)
  let e2 (u0 : M) : M := (t84 (M := M) (e0 u0) ((show M from (t28 (M := M)))))
  let e3 (u0 : M) : M := (t84 (M := M) (e0 u0) (a5))
  let e4 (u0 : M) : M := (t84 (M := M) (e0 u0) (a6))
  let e5 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (a1))
  let e6 (u0 : M) : Prop := (t10 (M := M) (e2 u0) (a2))
  let e7 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e3 u0) u1)
  let e8 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e4 u0) u1)
  let e9 (u0 : M) (u1 : M) : M := (t84 (M := M) (e0 u0) u1)
  let e10 (u0 : M) : M := (t29 (M := M) u0)
  let e11 (u0 : M) (u1 : M) : M := (t84 (M := M) (e0 u0) (e10 u1))
  let e12 (u0 : M) (u1 : M) : M := (t84 (M := M) (a3) (e9 u0 u1))
  let e13 (u0 : M) (u1 : M) : M := (t84 (M := M) (a4) (e9 u0 u1))
  let e14 (u0 : M) : Prop := (t48 (M := M) u0 (a5))
  let e15 (u0 : M) : Prop := (t48 (M := M) u0 (a6))
  let e16 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e11 u0 u1) (e12 u0 u1))
  let e17 (u0 : M) (u1 : M) : Prop := (t10 (M := M) (e11 u0 u1) (e13 u0 u1))
  let e18 (u0 : M) (u1 : M) : Prop := (t0 (e14 u1) (e16 u0 u1))
  let e19 (u0 : M) (u1 : M) : Prop := (t0 (e15 u1) (e17 u0 u1))
  let e20 (u0 : M) (u1 : M) : Prop := (t2 (e5 u0) (e7 u0 u1))
  let e21 (u0 : M) (u1 : M) : Prop := (t2 (e6 u0) (e8 u0 u1))
  let e22 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e18 u0 x0_0)))
  let e23 (u0 : M) : Prop := (t8 (M := M) (fun x0_0 : M => (e19 u0 x0_0)))
  let e24 (u0 : M) (u1 : M) : Prop := (t2 (e20 u0 u1) (e22 u0))
  let e25 (u0 : M) (u1 : M) : Prop := (t2 (e21 u0 u1) (e23 u0))
  let e26 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e24 x0_0 u0)))
  let e27 (u0 : M) : Prop := (t9 (M := M) (fun x0_0 : M => (e25 x0_0 u0)))
  let e33  : Prop := (t0 (a0) ((show Prop from (t10 (M := M) ((show M from (t110 (M := M) (a1) (a3) (a5)))) ((show M from (t110 (M := M) (a2) (a4) (a6))))))))
  have v0 := fun z0 : M => p349 (M := M) (a0) (e2 z0) (a1) (a2) (h0)
  have v1 := fun z0 : M => p1479 (M := M) (a0) (e0 z0) (a5) (a6) (h2)
  have v2 := fun z0 : M => fun z1 : M => p348 (M := M) (a0) (e3 z0) (e4 z0) z1 (v1 z0)
  have v3 := fun z0 : M => fun z1 : M => p196 (a0) (e5 z0) (e6 z0) (e7 z0 z1) (e8 z0 z1) (v0 z0) (v2 z0 z1)
  have v4 := fun z0 : M => p890 (M := M) (a0) z0 (a5) (a6) (h2)
  have v5 := fun z0 : M => fun z1 : M => p1477 (M := M) (a0) (a3) (a4) (e9 z0 z1) (h1)
  have v6 := fun z0 : M => fun z1 : M => p349 (M := M) (a0) (e11 z0 z1) (e12 z0 z1) (e13 z0 z1) (v5 z0 z1)
  have v7 := fun z0 : M => fun z1 : M => p188 (a0) (e14 z1) (e15 z1) (e16 z0 z1) (e17 z0 z1) (v4 z1) (v6 z0 z1)
  have v8 := fun z0 : M => p371 (M := M) (a0) (fun w1 : M => (e18 z0 w1)) (fun w1 : M => (e19 z0 w1)) ((fun w1 : M => v7 z0 w1))
  have v9 := fun z0 : M => fun z1 : M => p196 (a0) (e20 z0 z1) (e21 z0 z1) (e22 z0) (e23 z0) (v3 z0 z1) (v8 z0)
  have v10 := fun z0 : M => p379 (M := M) (a0) (fun w1 : M => (e24 w1 z0)) (fun w1 : M => (e25 w1 z0)) ((fun w1 : M => v9 w1 z0))
  have v11 := p584 (M := M) (a0) (fun w1 : M => (e26 w1)) (fun w1 : M => (e27 w1)) ((fun w1 : M => v10 w1))
  have v12 := p748 (M := M) (a0) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e26 x0_0))))) ((show (M → Prop) from (t15 (M := M) (fun x0_0 : M => (e27 x0_0))))) (v11)
  have v13 : (e33) := (show (e33) from v12)
  exact v13
-- Actual MMB 1896 receq
theorem p1901 (a0 : Prop) (a1 : M) (a2 : (M → Prop)) (a3 : M) (a4 : M) (h0 : (t0 (a0) (t10 (M := M) (a3) (a4)))) : (t0 (a0) (t10 (M := M) (t110 (M := M) (a1) (a2) (a3)) (t110 (M := M) (a1) (a2) (a4)))) := by
  have v0 := p354 (M := M) (a0) (a1)
  have v1 := p562 (M := M) (a0) (a2)
  have v2 := p1895 (M := M) (a0) (a1) (a1) (a2) (a2) (a3) (a4) (v0) (v1) (h0)
  exact v2
-- Actual MMB 1902 receq3
theorem p1902 (a0 : M) (a1 : (M → Prop)) (a2 : M) (a3 : M)  : (t0 (t10 (M := M) (a2) (a3)) (t10 (M := M) (t110 (M := M) (a0) (a1) (a2)) (t110 (M := M) (a0) (a1) (a3)))) := by
  let e0  : Prop := (t10 (M := M) (a2) (a3))
  have v0 := p8 (e0)
  have v1 := p1901 (M := M) (e0) (a0) (a1) (a2) (a3) (v0)
  exact v1

end ZF209.MM0ModelReplay
end

section
/-! unit: LiteralPairModelAlignment (from ProofSources/LiteralPairModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- The ORIGINAL MM0 pairing value equals the independently represented exact Cantor function in every PA model. -/
lemma literalPair_modelCantor (a b : M) : t63 a b=modelCantor a b := by
 have hd := p1126 (t45 (t44 a b) (t29 (t44 a b))) t31 (p1251 (t44 a b))
 change t56 ((a+b)*((a+b)+1)) 2 * 2=(a+b)*((a+b)+1) at hd
 apply modelCantor_unique
 change 2*(t56 ((a+b)*((a+b)+1)) 2+b)=(a+b)*((a+b)+1)+2*b
 rw [mul_add,mul_comm 2,hd]
end ZF209.MM0ModelReplay
end

section
/-! unit: LiteralProjectionModelAlignment (from ProofSources/LiteralProjectionModelAlignment.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalFst_modelUnpairLeft (n : M) : t64 n=modelUnpairLeft n := by
 have h := p1277 (modelUnpairLeft n) (modelUnpairRight n)
 change t64 (t63 (modelUnpairLeft n) (modelUnpairRight n))=modelUnpairLeft n at h
 rw [literalPair_modelCantor,modelUnpair_reconstruct] at h
 exact h
lemma literalSnd_modelUnpairRight (n : M) : t65 n=modelUnpairRight n := by
 have h := p1278 (modelUnpairLeft n) (modelUnpairRight n)
 change t65 (t63 (modelUnpairLeft n) (modelUnpairRight n))=modelUnpairRight n at h
 rw [literalPair_modelCantor,modelUnpair_reconstruct] at h
 exact h
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralPsetMembershipCertificate (from ProofSources/ModelLiteralPsetMembershipCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalPair_projections (s : M) : t63 (t64 s) (t65 s)=s := by
 rw [literalPair_modelCantor,literalFst_modelUnpairLeft,literalSnd_modelUnpairRight,modelUnpair_reconstruct]
lemma literalPset_unpair (s k : M) : t109 s k ↔ mm0BetaMembership (modelUnpairLeft s) (modelUnpairRight s) k := by
 have h := literalPset_beta (t64 s) (t65 s) k
 rw [literalPair_projections,literalFst_modelUnpairLeft,literalSnd_modelUnpairRight] at h
 exact h
/-- Free parameter zero is the actual set code, not a standard numeral. -/
def literalPsetMembershipFormula : ArithmeticSemiformula Nat 1 :=
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairLeftGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.fvar 0) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (unpairRightGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.fvar 0) :> (![])))) (mm0BetaMembershipFormula ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))
lemma literalPsetMembershipFormula_eval (e : Nat → M) (k : M) :
 literalPsetMembershipFormula.Eval ![k] e ↔ t109 (e 0) k := by
 have hl (b s : M) : unpairLeftGraph.val.Evalb ![b,s] ↔ b=modelUnpairLeft s :=
  graphValue_spec unpairLeftGraph unpairLeftGraph_total b ![s]
 have hr (c s : M) : unpairRightGraph.val.Evalb ![c,s] ↔ c=modelUnpairRight s :=
  graphValue_spec unpairRightGraph unpairRightGraph_total c ![s]
 simp [literalPsetMembershipFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
 Matrix.comp_vecCons',Matrix.empty_eq]
 have hv (x:M) : (fun _ : Fin 1=>x)=![x] := by
  funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp only [hv]
 change (∃b,unpairLeftGraph.val.Evalb ![b,e 0] ∧ ∃c,unpairRightGraph.val.Evalb ![c,e 0] ∧ mm0BetaMembershipFormula.Eval ![k,b,c] e) ↔ _
 simp only [hl,hr,exists_eq_left,mm0BetaMembership_eval]
 exact (literalPset_unpair (e 0) k).symm

def literalPsetMembership_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun v=>t109 (e 0) (v 0)) where
 formula := literalPsetMembershipFormula
 correct := by
  intro v
  have hv : ![v 0]=v := by funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  rw [←hv]
  exact (literalPsetMembershipFormula_eval e (v 0)).symm
end ZF209.MM0ModelReplay
end

section
/-! unit: ModelLiteralApplicationCertificate (from ProofSources/ModelLiteralApplicationCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelReplay
open ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma literalApply_modelApply (A : M → Prop) (x : M) :
 t84 A x = modelApply A x := by
 unfold t84 t16 t15 t40 modelApply
 simp only [literalPair_modelCantor]

def literalApply_certificate {e : Nat → M} {A : M → Prop}
 (p : FormulaCertificate e 1 (fun v => A (v 0))) :
 FunctionGraphCertificate e 1 (fun v => t84 A (v 0)) where
 formula := p.application.formula
 correct := by
   intro v y
   rw [literalApply_modelApply]
   exact p.application.correct v y
end ZF209.MM0ModelReplay
end


