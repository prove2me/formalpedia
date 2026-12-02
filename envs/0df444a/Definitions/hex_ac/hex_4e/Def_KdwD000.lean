-- Prove2me | Definitions.hex_ac.hex_4e.Def_KdwD000
-- name    : KdwD000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T04:03:19.350757+00:00
-- url     : https://prove2.me/theorems/ac4e0829-11bd-55a7-a7fd-eceaa1f8f306
-- title:
--   Definitions bundle KdwD000
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The declarations and their proofs are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 544 declarations of that development: 453 definitions, 62 inductive types or structures, 2 instances and 27 theorems. The definitions and types are `AesGcmAllFw.CpuHas`, `AesGcmAllFw.Done`, `AesGcmAllFw.Gate`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllFw.Readable`, `AesGcmAllFw.Slice`, `AesGcmAllFw.hi`, `AesGcmAllFw.kdBits`, `AesGcmAllFw.lo`, `AesGcmAllFw.mkS`, `AesGcmAllFw.pm`, `AesGcmAllFw.rev64`, `AesGcmAllFw.revD`, `AesGcmAllFw.upd`, `AesGcmGh.G`, `AesGcmGh.K`, `AesGcmGh.Pgcm`, `AesGcmGh.Rc`, `AesGcmGh.c64`, `AesGcmGh.phi`, `AesGcmGh.poly`, `AesGcmGh.polyOf`, `AesGcmGh.vstep`, `AesGcmGh.ι`, `AesGcmKdec.L16`, `AesGcmKdec.accH`, `AesGcmKdec.accL`, `AesGcmKdec.accM`, `AesGcmKdec.addTop`, `AesGcmKdec.aesePerm`, `AesGcmKdec.aggSum`, `AesGcmKdec.bswap32`, `AesGcmKdec.mcByte`, `AesGcmKdec.red8`, `AesGcmKdec.rev32q`, `AesGcmKdec.swap64`, `AesGcmKdec.wst`, `AesGcmKdw.A`, `AesGcmKdw.A.den` and 475 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Base.Aes`, `Base.Agg`, `Base.Ctr`, `Bits`, `BodyChain`, `BodyMath`, `BodyRegs`, `Casc1Chain`, `Casc1Regs`, `Casc2Chain`, `Casc2Regs`, `Casc3Chain`, `Casc3Regs`, `Casc4Chain`, `Casc4Regs`, `Casc5Chain`, `Casc5Regs`, `Casc6Chain`, `Casc6Regs`, `Casc7Chain`, `Casc7Regs`, `Ends`, `FinChain`, `FinRegs`, `Front`, `FrontHead`, `FrontLoad`, `FrontPro`, `Fw.Call`, `Fw.Exec`, `Fw.Mem`, `Fw.MkS`, `Fw.Pieces`, `Fw.Program`, `Fw.SepCore`, `Fw.Vec`, `Ghash.Field`, `Ghash.Math`, `GlueBack`, `GlueLayout`, `GluePre`, `HeadChain`, `HeadRegs`, `Iface`, `K192.BodyChain`, `K192.BodyMath`, `K192.BodyRegs`, `K192.Casc1Chain`, `K192.Casc1Regs`, `K192.Casc2Chain`, `K192.Casc2Regs`, `K192.Casc3Chain`, `K192.Casc3Regs`, `K192.Casc4Chain`, `K192.Casc4Regs`, `K192.Casc5Chain`, `K192.Casc5Regs`, `K192.Casc6Chain`, `K192.Casc6Regs`, `K192.Casc7Chain`, `K192.Casc7Regs`, `K192.Ends`, `K192.FinChain`, `K192.FinRegs`, `K192.Front`, `K192.FrontHead`, `K192.FrontLoad`, `K192.FrontPro`, `K192.GlueLayout`, `K192.HeadChain`, `K192.HeadRegs`, `K192.Iface`, `K192.LoadChain`, `K192.LoadRegs`, `K192.Loop`, `K192.LoopInv`, `K192.LoopMath`, `K192.Stage1Chain`, `K192.Stage1Regs`, `K192.Stage2Chain`, `K192.Stage2Regs`, `K192.Stage3Chain`, `K192.Stage3Regs`, `K192.Stage4Chain`, `K192.Stage4Regs`, `K192.Stage5Chain`, `K192.Stage5Regs`, `K192.Stage6Chain`, `K192.Stage6Regs`, `K192.Stage7Chain`, `K192.Stage7Regs`, `K192.TRunDefs`, `K192.TRunInv`, `K192.TStartChain`, `K192.TStartRegs`, `K192.TailChain`, `K192.TailRegs`, `K192.Wok`, `K256.BodyChain`, `K256.BodyMath`, `K256.BodyRegs`, `K256.Casc1Chain`, `K256.Casc1Regs`, `K256.Casc2Chain`, `K256.Casc2Regs`, `K256.Casc3Chain`, `K256.Casc3Regs`, `K256.Casc4Chain`, `K256.Casc4Regs`, `K256.Casc5Chain`, `K256.Casc5Regs`, `K256.Casc6Chain`, `K256.Casc6Regs`, `K256.Casc7Chain`, `K256.Casc7Regs`, `K256.Ends`, `K256.FinChain`, `K256.FinRegs`, `K256.Front`, `K256.FrontHead`, `K256.FrontLoad`, `K256.FrontPro`, `K256.GlueLayout`, `K256.HeadChain`, `K256.HeadRegs`, `K256.Iface`, `K256.LoadChain`, `K256.LoadRegs`, `K256.Loop`, `K256.LoopInv`, `K256.LoopMath`, `K256.Stage1Chain`, `K256.Stage1Regs`, `K256.Stage2Chain`, `K256.Stage2Regs`, `K256.Stage3Chain`, `K256.Stage3Regs`, `K256.Stage4Chain`, `K256.Stage4Regs`, `K256.Stage5Chain`, `K256.Stage5Regs`, `K256.Stage6Chain`, `K256.Stage6Regs`, `K256.Stage7Chain`, `K256.Stage7Regs`, `K256.TRunDefs`, `K256.TRunInv`, `K256.TStartChain`, `K256.TStartRegs`, `K256.TailChain`, `K256.TailRegs`, `K256.Wok`, `LoadChain`, `LoadRegs`, `Loop`, `LoopInv`, `LoopMath`, `Ops`, `Run`, `Stage1Chain`, `Stage1Regs`, `Stage2Chain`, `Stage2Regs`, `Stage3Chain`, `Stage3Regs`, `Stage4Chain`, `Stage4Regs`, `Stage5Chain`, `Stage5Regs`, `Stage6Chain`, `Stage6Regs`, `Stage7Chain`, `Stage7Regs`, `Sym`, `Sym2`, `TRunDefs`, `TRunInv`, `TStartChain`, `TStartRegs`, `TailChain`, `TailRegs`, `Wok`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebianAll_Spec`, `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`.
--
--   **Imported by** (directly, in this split): the statements `AesGcmAllFw_Reach_done`, `AesGcmAllFw.Reach.done_dd`, `AesGcmAllFw_canRead_slice`, `AesGcmAllFw.canRead_slice_dd`, `AesGcmKdw192_Casc1Seg_agree`, `AesGcmKdw192.Casc1Seg.agree_dd`, `AesGcmKdw192_Casc1Seg_out_flags`, `AesGcmKdw192.Casc1Seg.out_flags_dd`, `AesGcmKdw192_Casc1Seg_out_mem`, `AesGcmKdw192.Casc1Seg.out_mem_dd`, `AesGcmKdw192_Casc1Seg_out_v1`, `AesGcmKdw192_Casc1Seg_out_v12`, `AesGcmKdw192.Casc1Seg.out_v12_dd`, `AesGcmKdw192_Casc1Seg_out_v16`, `AesGcmKdw192.Casc1Seg.out_v16_dd`, `AesGcmKdw192_Casc1Seg_out_v17`, `AesGcmKdw192.Casc1Seg.out_v17_dd`, `AesGcmKdw192_Casc1Seg_out_v18`, `AesGcmKdw192.Casc1Seg.out_v18_dd`, `AesGcmKdw192_Casc1Seg_out_v19`, `AesGcmKdw192.Casc1Seg.out_v19_dd`, `AesGcmKdw192.Casc1Seg.out_v1_dd`, `AesGcmKdw192_Casc1Seg_out_v2`, `AesGcmKdw192_Casc1Seg_out_v20`, `AesGcmKdw192.Casc1Seg.out_v20_dd`, `AesGcmKdw192_Casc1Seg_out_v21`, `AesGcmKdw192.Casc1Seg.out_v21_dd`, `AesGcmKdw192_Casc1Seg_out_v22`, `AesGcmKdw192.Casc1Seg.out_v22_dd`, `AesGcmKdw192_Casc1Seg_out_v23`, `AesGcmKdw192.Casc1Seg.out_v23_dd`, `AesGcmKdw192_Casc1Seg_out_v24`, `AesGcmKdw192.Casc1Seg.out_v24_dd`, `AesGcmKdw192_Casc1Seg_out_v25`, `AesGcmKdw192.Casc1Seg.out_v25_dd`, `AesGcmKdw192_Casc1Seg_out_v29`, `AesGcmKdw192.Casc1Seg.out_v29_dd`, `AesGcmKdw192.Casc1Seg.out_v2_dd`, `AesGcmKdw192_Casc1Seg_out_v3`, `AesGcmKdw192_Casc1Seg_out_v30`, `AesGcmKdw192.Casc1Seg.out_v30_dd`, `AesGcmKdw192_Casc1Seg_out_v31`, `AesGcmKdw192.Casc1Seg.out_v31_dd`, `AesGcmKdw192.Casc1Seg.out_v3_dd`, `AesGcmKdw192_Casc1Seg_out_v4`, `AesGcmKdw192.Casc1Seg.out_v4_dd`, `AesGcmKdw192_Casc1Seg_out_v5`, `AesGcmKdw192.Casc1Seg.out_v5_dd`, `AesGcmKdw192_Casc1Seg_out_v6`, `AesGcmKdw192.Casc1Seg.out_v6_dd`, `AesGcmKdw192_Casc1Seg_out_v7`, `AesGcmKdw192.Casc1Seg.out_v7_dd`, `AesGcmKdw192_Casc1Seg_out_v9`, `AesGcmKdw192.Casc1Seg.out_v9_dd`, `AesGcmKdw192_Casc2Seg_agree`, `AesGcmKdw192.Casc2Seg.agree_dd`, `AesGcmKdw192_Casc2Seg_out_flags`, `AesGcmKdw192.Casc2Seg.out_flags_dd`, `AesGcmKdw192_Casc2Seg_out_mem`, `AesGcmKdw192.Casc2Seg.out_mem_dd`, `AesGcmKdw192_Casc2Seg_out_v1`, `AesGcmKdw192_Casc2Seg_out_v12`, `AesGcmKdw192.Casc2Seg.out_v12_dd`, `AesGcmKdw192_Casc2Seg_out_v16`, `AesGcmKdw192.Casc2Seg.out_v16_dd`, `AesGcmKdw192_Casc2Seg_out_v17`, `AesGcmKdw192.Casc2Seg.out_v17_dd`, `AesGcmKdw192_Casc2Seg_out_v18`, `AesGcmKdw192.Casc2Seg.out_v18_dd`, `AesGcmKdw192_Casc2Seg_out_v19`, `AesGcmKdw192.Casc2Seg.out_v19_dd`, `AesGcmKdw192.Casc2Seg.out_v1_dd`, `AesGcmKdw192_Casc2Seg_out_v20`, `AesGcmKdw192.Casc2Seg.out_v20_dd`, `AesGcmKdw192_Casc2Seg_out_v21`, `AesGcmKdw192.Casc2Seg.out_v21_dd`, `AesGcmKdw192_Casc2Seg_out_v22`, `AesGcmKdw192.Casc2Seg.out_v22_dd`, `AesGcmKdw192_Casc2Seg_out_v23`, `AesGcmKdw192.Casc2Seg.out_v23_dd`, `AesGcmKdw192_Casc2Seg_out_v24`, `AesGcmKdw192.Casc2Seg.out_v24_dd`, `AesGcmKdw192_Casc2Seg_out_v25`, `AesGcmKdw192.Casc2Seg.out_v25_dd`, `AesGcmKdw192_Casc2Seg_out_v29`, `AesGcmKdw192.Casc2Seg.out_v29_dd`, `AesGcmKdw192_Casc2Seg_out_v3`, `AesGcmKdw192_Casc2Seg_out_v30`, `AesGcmKdw192.Casc2Seg.out_v30_dd`, `AesGcmKdw192_Casc2Seg_out_v31`, `AesGcmKdw192.Casc2Seg.out_v31_dd`, `AesGcmKdw192.Casc2Seg.out_v3_dd`, `AesGcmKdw192_Casc2Seg_out_v4`, `AesGcmKdw192.Casc2Seg.out_v4_dd`, `AesGcmKdw192_Casc2Seg_out_v5`, `AesGcmKdw192.Casc2Seg.out_v5_dd`, `AesGcmKdw192_Casc2Seg_out_v6`, `AesGcmKdw192.Casc2Seg.out_v6_dd`, `AesGcmKdw192_Casc2Seg_out_v7`, `AesGcmKdw192.Casc2Seg.out_v7_dd`, `AesGcmKdw192_Casc2Seg_out_v9`, `AesGcmKdw192.Casc2Seg.out_v9_dd`, `AesGcmKdw192_Casc3Seg_agree`, `AesGcmKdw192.Casc3Seg.agree_dd`, `AesGcmKdw192_Casc3Seg_out_flags`, `AesGcmKdw192.Casc3Seg.out_flags_dd`, `AesGcmKdw192_Casc3Seg_out_mem`, `AesGcmKdw192.Casc3Seg.out_mem_dd`, `AesGcmKdw192_Casc3Seg_out_v1`, `AesGcmKdw192_Casc3Seg_out_v12`, `AesGcmKdw192.Casc3Seg.out_v12_dd`, `AesGcmKdw192_Casc3Seg_out_v16`, `AesGcmKdw192.Casc3Seg.out_v16_dd`, `AesGcmKdw192_Casc3Seg_out_v17`, `AesGcmKdw192.Casc3Seg.out_v17_dd`, `AesGcmKdw192_Casc3Seg_out_v18`, `AesGcmKdw192.Casc3Seg.out_v18_dd`, `AesGcmKdw192_Casc3Seg_out_v19`, `AesGcmKdw192.Casc3Seg.out_v19_dd`, `AesGcmKdw192.Casc3Seg.out_v1_dd`, `AesGcmKdw192_Casc3Seg_out_v20`, `AesGcmKdw192.Casc3Seg.out_v20_dd`, `AesGcmKdw192_Casc3Seg_out_v21`, `AesGcmKdw192.Casc3Seg.out_v21_dd`, `AesGcmKdw192_Casc3Seg_out_v22`, `AesGcmKdw192.Casc3Seg.out_v22_dd`, `AesGcmKdw192_Casc3Seg_out_v23`, `AesGcmKdw192.Casc3Seg.out_v23_dd`, `AesGcmKdw192_Casc3Seg_out_v24`, `AesGcmKdw192.Casc3Seg.out_v24_dd`, `AesGcmKdw192_Casc3Seg_out_v25`, `AesGcmKdw192.Casc3Seg.out_v25_dd`, `AesGcmKdw192_Casc3Seg_out_v29`, `AesGcmKdw192.Casc3Seg.out_v29_dd`, `AesGcmKdw192_Casc3Seg_out_v30`, `AesGcmKdw192.Casc3Seg.out_v30_dd`, `AesGcmKdw192_Casc3Seg_out_v31`, `AesGcmKdw192.Casc3Seg.out_v31_dd`, `AesGcmKdw192_Casc3Seg_out_v4`, `AesGcmKdw192.Casc3Seg.out_v4_dd`, `AesGcmKdw192_Casc3Seg_out_v5`, `AesGcmKdw192.Casc3Seg.out_v5_dd`, `AesGcmKdw192_Casc3Seg_out_v6`, `AesGcmKdw192.Casc3Seg.out_v6_dd`, `AesGcmKdw192_Casc3Seg_out_v7`, `AesGcmKdw192.Casc3Seg.out_v7_dd`, `AesGcmKdw192_Casc3Seg_out_v9`, `AesGcmKdw192.Casc3Seg.out_v9_dd`, `AesGcmKdw192_Casc4Seg_agree`, `AesGcmKdw192.Casc4Seg.agree_dd`, `AesGcmKdw192_Casc4Seg_out_flags`, `AesGcmKdw192.Casc4Seg.out_flags_dd`, `AesGcmKdw192_Casc4Seg_out_mem`, `AesGcmKdw192.Casc4Seg.out_mem_dd`, `AesGcmKdw192_Casc4Seg_out_v1`, `AesGcmKdw192_Casc4Seg_out_v12`, `AesGcmKdw192.Casc4Seg.out_v12_dd`, `AesGcmKdw192_Casc4Seg_out_v16`, `AesGcmKdw192.Casc4Seg.out_v16_dd`, `AesGcmKdw192_Casc4Seg_out_v17`, `AesGcmKdw192.Casc4Seg.out_v17_dd`, `AesGcmKdw192_Casc4Seg_out_v18`, `AesGcmKdw192.Casc4Seg.out_v18_dd`, `AesGcmKdw192_Casc4Seg_out_v19`, `AesGcmKdw192.Casc4Seg.out_v19_dd`, `AesGcmKdw192.Casc4Seg.out_v1_dd`, `AesGcmKdw192_Casc4Seg_out_v20`, `AesGcmKdw192.Casc4Seg.out_v20_dd`, `AesGcmKdw192_Casc4Seg_out_v21`, `AesGcmKdw192.Casc4Seg.out_v21_dd`, `AesGcmKdw192_Casc4Seg_out_v22`, `AesGcmKdw192.Casc4Seg.out_v22_dd`, `AesGcmKdw192_Casc4Seg_out_v23`, `AesGcmKdw192.Casc4Seg.out_v23_dd`, `AesGcmKdw192_Casc4Seg_out_v24`, `AesGcmKdw192.Casc4Seg.out_v24_dd`, `AesGcmKdw192_Casc4Seg_out_v25`, `AesGcmKdw192.Casc4Seg.out_v25_dd`, `AesGcmKdw192_Casc4Seg_out_v29`, `AesGcmKdw192.Casc4Seg.out_v29_dd`, `AesGcmKdw192_Casc4Seg_out_v30`, `AesGcmKdw192.Casc4Seg.out_v30_dd`, `AesGcmKdw192_Casc4Seg_out_v31`, `AesGcmKdw192.Casc4Seg.out_v31_dd`, `AesGcmKdw192_Casc4Seg_out_v5`, `AesGcmKdw192.Casc4Seg.out_v5_dd`, `AesGcmKdw192_Casc4Seg_out_v6`, `AesGcmKdw192.Casc4Seg.out_v6_dd`, `AesGcmKdw192_Casc4Seg_out_v7`, `AesGcmKdw192.Casc4Seg.out_v7_dd`, `AesGcmKdw192_Casc4Seg_out_v9`, `AesGcmKdw192.Casc4Seg.out_v9_dd`, `AesGcmKdw192_Casc5Seg_agree`, `AesGcmKdw192.Casc5Seg.agree_dd`, `AesGcmKdw192_Casc5Seg_out_flags`, `AesGcmKdw192.Casc5Seg.out_flags_dd`, `AesGcmKdw192_Casc5Seg_out_mem`, `AesGcmKdw192.Casc5Seg.out_mem_dd`, `AesGcmKdw192_Casc5Seg_out_v1`, `AesGcmKdw192_Casc5Seg_out_v12`, `AesGcmKdw192.Casc5Seg.out_v12_dd`, `AesGcmKdw192_Casc5Seg_out_v16`, `AesGcmKdw192.Casc5Seg.out_v16_dd`, `AesGcmKdw192_Casc5Seg_out_v17`, `AesGcmKdw192.Casc5Seg.out_v17_dd`, `AesGcmKdw192_Casc5Seg_out_v18`, `AesGcmKdw192.Casc5Seg.out_v18_dd`, `AesGcmKdw192_Casc5Seg_out_v19`, `AesGcmKdw192.Casc5Seg.out_v19_dd`, `AesGcmKdw192.Casc5Seg.out_v1_dd`, `AesGcmKdw192_Casc5Seg_out_v20`, `AesGcmKdw192.Casc5Seg.out_v20_dd`, `AesGcmKdw192_Casc5Seg_out_v21`, `AesGcmKdw192.Casc5Seg.out_v21_dd`, `AesGcmKdw192_Casc5Seg_out_v22`, `AesGcmKdw192.Casc5Seg.out_v22_dd`, `AesGcmKdw192_Casc5Seg_out_v23`, `AesGcmKdw192.Casc5Seg.out_v23_dd`, `AesGcmKdw192_Casc5Seg_out_v24`, `AesGcmKdw192.Casc5Seg.out_v24_dd`, `AesGcmKdw192_Casc5Seg_out_v25`, `AesGcmKdw192.Casc5Seg.out_v25_dd`, `AesGcmKdw192_Casc5Seg_out_v29`, `AesGcmKdw192.Casc5Seg.out_v29_dd`, `AesGcmKdw192_Casc5Seg_out_v30`, `AesGcmKdw192.Casc5Seg.out_v30_dd`, `AesGcmKdw192_Casc5Seg_out_v31`, `AesGcmKdw192.Casc5Seg.out_v31_dd`, `AesGcmKdw192_Casc5Seg_out_v6`, `AesGcmKdw192.Casc5Seg.out_v6_dd`, `AesGcmKdw192_Casc5Seg_out_v7`, `AesGcmKdw192.Casc5Seg.out_v7_dd`, `AesGcmKdw192_Casc5Seg_out_v9`, `AesGcmKdw192.Casc5Seg.out_v9_dd`, `AesGcmKdw192_Casc6Seg_agree`, `AesGcmKdw192.Casc6Seg.agree_dd`, `AesGcmKdw192_Casc6Seg_out_flags`, `AesGcmKdw192.Casc6Seg.out_flags_dd`, `AesGcmKdw192_Casc6Seg_out_mem`, `AesGcmKdw192.Casc6Seg.out_mem_dd`, `AesGcmKdw192_Casc6Seg_out_v1`, `AesGcmKdw192_Casc6Seg_out_v12`, `AesGcmKdw192.Casc6Seg.out_v12_dd`, `AesGcmKdw192_Casc6Seg_out_v16`, `AesGcmKdw192.Casc6Seg.out_v16_dd`, `AesGcmKdw192_Casc6Seg_out_v17`, `AesGcmKdw192.Casc6Seg.out_v17_dd`, `AesGcmKdw192_Casc6Seg_out_v18`, `AesGcmKdw192.Casc6Seg.out_v18_dd`, `AesGcmKdw192_Casc6Seg_out_v19`, `AesGcmKdw192.Casc6Seg.out_v19_dd`, `AesGcmKdw192.Casc6Seg.out_v1_dd`, `AesGcmKdw192_Casc6Seg_out_v20`, `AesGcmKdw192.Casc6Seg.out_v20_dd`, `AesGcmKdw192_Casc6Seg_out_v21`, `AesGcmKdw192.Casc6Seg.out_v21_dd`, `AesGcmKdw192_Casc6Seg_out_v22`, `AesGcmKdw192.Casc6Seg.out_v22_dd`, `AesGcmKdw192_Casc6Seg_out_v23`, `AesGcmKdw192.Casc6Seg.out_v23_dd`, `AesGcmKdw192_Casc6Seg_out_v24`, `AesGcmKdw192.Casc6Seg.out_v24_dd`, `AesGcmKdw192_Casc6Seg_out_v25`, `AesGcmKdw192.Casc6Seg.out_v25_dd`, `AesGcmKdw192_Casc6Seg_out_v29`, `AesGcmKdw192.Casc6Seg.out_v29_dd`, `AesGcmKdw192_Casc6Seg_out_v30`, `AesGcmKdw192.Casc6Seg.out_v30_dd`, `AesGcmKdw192_Casc6Seg_out_v31`, `AesGcmKdw192.Casc6Seg.out_v31_dd`, `AesGcmKdw192_Casc6Seg_out_v7`, `AesGcmKdw192.Casc6Seg.out_v7_dd`, `AesGcmKdw192_Casc6Seg_out_v9`, `AesGcmKdw192.Casc6Seg.out_v9_dd`, `AesGcmKdw192_HeadSeg_out_flags`, `AesGcmKdw192.HeadSeg.out_flags_dd`, `AesGcmKdw192_HeadSeg_out_x10`, `AesGcmKdw192.HeadSeg.out_x10_dd`, `AesGcmKdw192_HeadSeg_out_x16`, `AesGcmKdw192.HeadSeg.out_x16_dd`, `AesGcmKdw192_HeadSeg_out_x3`, `AesGcmKdw192.HeadSeg.out_x3_dd`, `AesGcmKdw192_HeadSeg_out_x4`, `AesGcmKdw192.HeadSeg.out_x4_dd`, `AesGcmKdw192_HeadSeg_out_x5`, `AesGcmKdw192.HeadSeg.out_x5_dd`, `AesGcmKdw192_HeadSeg_out_x8`, `AesGcmKdw192.HeadSeg.out_x8_dd`, `AesGcmKdw192_HeadSeg_out_x9`, `AesGcmKdw192.HeadSeg.out_x9_dd`, `AesGcmKdw192_TStartSeg_agree`, `AesGcmKdw192.TStartSeg.agree_dd`, `AesGcmKdw192_TStartSeg_out_flags`, `AesGcmKdw192.TStartSeg.out_flags_dd`, `AesGcmKdw192_TStartSeg_out_mem`, `AesGcmKdw192.TStartSeg.out_mem_dd`, `AesGcmKdw192_TStartSeg_out_v1`, `AesGcmKdw192_TStartSeg_out_v12`, `AesGcmKdw192.TStartSeg.out_v12_dd`, `AesGcmKdw192_TStartSeg_out_v16`, `AesGcmKdw192.TStartSeg.out_v16_dd`, `AesGcmKdw192.TStartSeg.out_v1_dd`, `AesGcmKdw192_TStartSeg_out_v2`, `AesGcmKdw192_TStartSeg_out_v20`, `AesGcmKdw192.TStartSeg.out_v20_dd`, `AesGcmKdw192_TStartSeg_out_v21`, `AesGcmKdw192.TStartSeg.out_v21_dd`, `AesGcmKdw192_TStartSeg_out_v22`, `AesGcmKdw192.TStartSeg.out_v22_dd`, `AesGcmKdw192_TStartSeg_out_v23`, `AesGcmKdw192.TStartSeg.out_v23_dd`, `AesGcmKdw192_TStartSeg_out_v24`, `AesGcmKdw192.TStartSeg.out_v24_dd`, `AesGcmKdw192_TStartSeg_out_v25`, `AesGcmKdw192.TStartSeg.out_v25_dd`, `AesGcmKdw192_TStartSeg_out_v29`, `AesGcmKdw192.TStartSeg.out_v29_dd`, `AesGcmKdw192.TStartSeg.out_v2_dd`, `AesGcmKdw192_TStartSeg_out_v3`, `AesGcmKdw192_TStartSeg_out_v30`, `AesGcmKdw192.TStartSeg.out_v30_dd`, `AesGcmKdw192_TStartSeg_out_v31`, `AesGcmKdw192.TStartSeg.out_v31_dd`, `AesGcmKdw192.TStartSeg.out_v3_dd`, `AesGcmKdw192_TStartSeg_out_v4`, `AesGcmKdw192.TStartSeg.out_v4_dd`, `AesGcmKdw192_TStartSeg_out_v5`, `AesGcmKdw192.TStartSeg.out_v5_dd`, `AesGcmKdw192_TStartSeg_out_v6`, `AesGcmKdw192.TStartSeg.out_v6_dd`, `AesGcmKdw192_TStartSeg_out_v7`, `AesGcmKdw192.TStartSeg.out_v7_dd`, `AesGcmKdw192_TStartSeg_out_v9`, `AesGcmKdw192.TStartSeg.out_v9_dd`, `AesGcmKdw192_TStartSeg_out_x0`, `AesGcmKdw192.TStartSeg.out_x0_dd`, `AesGcmKdw192_TStartSeg_out_x5`, `AesGcmKdw192.TStartSeg.out_x5_dd`, `AesGcmKdw192_aes12_gctr`, `AesGcmKdw192.aes12_gctr_dd`, `AesGcmKdw192_after_loop`, `AesGcmKdw192.after_loop_dd`, `AesGcmKdw192_at_of_load`, `AesGcmKdw192.at_of_load_dd`, `AesGcmKdw192_br_da4`, `AesGcmKdw192.br_da4_dd`, `AesGcmKdw192_casc1_step`, `AesGcmKdw192.casc1_step_dd`, `AesGcmKdw192_casc2_step`, `AesGcmKdw192.casc2_step_dd`, `AesGcmKdw192_casc3_step`, `AesGcmKdw192.casc3_step_dd`, `AesGcmKdw192_casc4_step`, `AesGcmKdw192.casc4_step_dd`, `AesGcmKdw192_casc5_step`, `AesGcmKdw192.casc5_step_dd`, `AesGcmKdw192_casc6_step`, `AesGcmKdw192.casc6_step_dd`, `AesGcmKdw192_chainBody`, `AesGcmKdw192.chainBody_dd`, `AesGcmKdw192_chainTail`, `AesGcmKdw192.chainTail_dd`, `AesGcmKdw192_ctrBlk_bytes`, `AesGcmKdw192.ctrBlk_bytes_dd`, `AesGcmKdw192_ext8_self`, `AesGcmKdw192.ext8_self_dd`, `AesGcmKdw192_fin_step`, `AesGcmKdw192.fin_step_dd`, `AesGcmKdw192_front_run`, `AesGcmKdw192.front_run_dd`, `AesGcmKdw192_goTStart`, `AesGcmKdw192.goTStart_dd`, `AesGcmKdw192_head_aes`, `AesGcmKdw192.head_aes_dd`, `AesGcmKdw192_head_misc`, `AesGcmKdw192.head_misc_dd`, `AesGcmKdw192_in_block`, `AesGcmKdw192.in_block_dd`, `AesGcmKdw192_ks_of_tail`, `AesGcmKdw192.ks_of_tail_dd`, `AesGcmKdw192_loop_to_tail`, `AesGcmKdw192.loop_to_tail_dd`, `AesGcmKdw192_out_of_ks`, `AesGcmKdw192.out_of_ks_dd`, `AesGcmKdw192_reachHead`, `AesGcmKdw192.reachHead_dd`, `AesGcmKdw192_run_mid`, `AesGcmKdw192.run_mid_dd`, `AesGcmKdw192_seg_ghash`, `AesGcmKdw192.seg_ghash_dd`, `AesGcmKdw192_stage1_step`, `AesGcmKdw192.stage1_step_dd`, `AesGcmKdw192_stage2_step`, `AesGcmKdw192.stage2_step_dd`, `AesGcmKdw192_stage3_step`, `AesGcmKdw192.stage3_step_dd`, `AesGcmKdw192_stage4_step`, `AesGcmKdw192.stage4_step_dd`, `AesGcmKdw192_stage5_step`, `AesGcmKdw192.stage5_step_dd`, `AesGcmKdw192_stage6_step`, `AesGcmKdw192.stage6_step_dd`, `AesGcmKdw192_stage7_step`, `AesGcmKdw192.stage7_step_dd`, `AesGcmKdw192_tab_read`, `AesGcmKdw192.tab_read_dd`, `AesGcmKdw192_tstart_step`, `AesGcmKdw192.tstart_step_dd`, `AesGcmKdw256_Casc1Seg_agree`, `AesGcmKdw256.Casc1Seg.agree_dd`, `AesGcmKdw256_Casc1Seg_out_flags`, `AesGcmKdw256.Casc1Seg.out_flags_dd`, `AesGcmKdw256_Casc1Seg_out_mem`, `AesGcmKdw256.Casc1Seg.out_mem_dd`, `AesGcmKdw256_Casc1Seg_out_v1`, `AesGcmKdw256_Casc1Seg_out_v12`, `AesGcmKdw256.Casc1Seg.out_v12_dd`, `AesGcmKdw256_Casc1Seg_out_v16`, `AesGcmKdw256.Casc1Seg.out_v16_dd`, `AesGcmKdw256_Casc1Seg_out_v17`, `AesGcmKdw256.Casc1Seg.out_v17_dd`, `AesGcmKdw256_Casc1Seg_out_v18`, `AesGcmKdw256.Casc1Seg.out_v18_dd`, `AesGcmKdw256_Casc1Seg_out_v19`, `AesGcmKdw256.Casc1Seg.out_v19_dd`, `AesGcmKdw256.Casc1Seg.out_v1_dd`, `AesGcmKdw256_Casc1Seg_out_v2`, `AesGcmKdw256_Casc1Seg_out_v20`, `AesGcmKdw256.Casc1Seg.out_v20_dd`, `AesGcmKdw256_Casc1Seg_out_v21`, `AesGcmKdw256.Casc1Seg.out_v21_dd`, `AesGcmKdw256_Casc1Seg_out_v22`, `AesGcmKdw256.Casc1Seg.out_v22_dd`, `AesGcmKdw256_Casc1Seg_out_v23`, `AesGcmKdw256.Casc1Seg.out_v23_dd`, `AesGcmKdw256_Casc1Seg_out_v24`, `AesGcmKdw256.Casc1Seg.out_v24_dd`, `AesGcmKdw256_Casc1Seg_out_v25`, `AesGcmKdw256.Casc1Seg.out_v25_dd`, `AesGcmKdw256_Casc1Seg_out_v29`, `AesGcmKdw256.Casc1Seg.out_v29_dd`, `AesGcmKdw256.Casc1Seg.out_v2_dd`, `AesGcmKdw256_Casc1Seg_out_v3`, `AesGcmKdw256_Casc1Seg_out_v30`, `AesGcmKdw256.Casc1Seg.out_v30_dd`, `AesGcmKdw256_Casc1Seg_out_v31`, `AesGcmKdw256.Casc1Seg.out_v31_dd`, `AesGcmKdw256.Casc1Seg.out_v3_dd`, `AesGcmKdw256_Casc1Seg_out_v4`, `AesGcmKdw256.Casc1Seg.out_v4_dd`, `AesGcmKdw256_Casc1Seg_out_v5`, `AesGcmKdw256.Casc1Seg.out_v5_dd`, `AesGcmKdw256_Casc1Seg_out_v6`, `AesGcmKdw256.Casc1Seg.out_v6_dd`, `AesGcmKdw256_Casc1Seg_out_v7`, `AesGcmKdw256.Casc1Seg.out_v7_dd`, `AesGcmKdw256_Casc1Seg_out_v9`, `AesGcmKdw256.Casc1Seg.out_v9_dd`, `AesGcmKdw256_Casc2Seg_agree`, `AesGcmKdw256.Casc2Seg.agree_dd`, `AesGcmKdw256_Casc2Seg_out_flags`, `AesGcmKdw256.Casc2Seg.out_flags_dd`, `AesGcmKdw256_Casc2Seg_out_mem`, `AesGcmKdw256.Casc2Seg.out_mem_dd`, `AesGcmKdw256_Casc2Seg_out_v1`, `AesGcmKdw256_Casc2Seg_out_v12`, `AesGcmKdw256.Casc2Seg.out_v12_dd`, `AesGcmKdw256_Casc2Seg_out_v16`, `AesGcmKdw256.Casc2Seg.out_v16_dd`, `AesGcmKdw256_Casc2Seg_out_v17`, `AesGcmKdw256.Casc2Seg.out_v17_dd`, `AesGcmKdw256_Casc2Seg_out_v18`, `AesGcmKdw256.Casc2Seg.out_v18_dd`, `AesGcmKdw256_Casc2Seg_out_v19`, `AesGcmKdw256.Casc2Seg.out_v19_dd`, `AesGcmKdw256.Casc2Seg.out_v1_dd`, `AesGcmKdw256_Casc2Seg_out_v20`, `AesGcmKdw256.Casc2Seg.out_v20_dd`, `AesGcmKdw256_Casc2Seg_out_v21`, `AesGcmKdw256.Casc2Seg.out_v21_dd`, `AesGcmKdw256_Casc2Seg_out_v22`, `AesGcmKdw256.Casc2Seg.out_v22_dd`, `AesGcmKdw256_Casc2Seg_out_v23`, `AesGcmKdw256.Casc2Seg.out_v23_dd`, `AesGcmKdw256_Casc2Seg_out_v24`, `AesGcmKdw256.Casc2Seg.out_v24_dd`, `AesGcmKdw256_Casc2Seg_out_v25`, `AesGcmKdw256.Casc2Seg.out_v25_dd`, `AesGcmKdw256_Casc2Seg_out_v29`, `AesGcmKdw256.Casc2Seg.out_v29_dd`, `AesGcmKdw256_Casc2Seg_out_v3`, `AesGcmKdw256_Casc2Seg_out_v30`, `AesGcmKdw256.Casc2Seg.out_v30_dd`, `AesGcmKdw256_Casc2Seg_out_v31`, `AesGcmKdw256.Casc2Seg.out_v31_dd`, `AesGcmKdw256.Casc2Seg.out_v3_dd`, `AesGcmKdw256_Casc2Seg_out_v4`, `AesGcmKdw256.Casc2Seg.out_v4_dd`, `AesGcmKdw256_Casc2Seg_out_v5`, `AesGcmKdw256.Casc2Seg.out_v5_dd`, `AesGcmKdw256_Casc2Seg_out_v6`, `AesGcmKdw256.Casc2Seg.out_v6_dd`, `AesGcmKdw256_Casc2Seg_out_v7`, `AesGcmKdw256.Casc2Seg.out_v7_dd`, `AesGcmKdw256_Casc2Seg_out_v9`, `AesGcmKdw256.Casc2Seg.out_v9_dd`, `AesGcmKdw256_Casc3Seg_agree`, `AesGcmKdw256.Casc3Seg.agree_dd`, `AesGcmKdw256_Casc3Seg_out_flags`, `AesGcmKdw256.Casc3Seg.out_flags_dd`, `AesGcmKdw256_Casc3Seg_out_mem`, `AesGcmKdw256.Casc3Seg.out_mem_dd`, `AesGcmKdw256_Casc3Seg_out_v1`, `AesGcmKdw256_Casc3Seg_out_v12`, `AesGcmKdw256.Casc3Seg.out_v12_dd`, `AesGcmKdw256_Casc3Seg_out_v16`, `AesGcmKdw256.Casc3Seg.out_v16_dd`, `AesGcmKdw256_Casc3Seg_out_v17`, `AesGcmKdw256.Casc3Seg.out_v17_dd`, `AesGcmKdw256_Casc3Seg_out_v18`, `AesGcmKdw256.Casc3Seg.out_v18_dd`, `AesGcmKdw256_Casc3Seg_out_v19`, `AesGcmKdw256.Casc3Seg.out_v19_dd`, `AesGcmKdw256.Casc3Seg.out_v1_dd`, `AesGcmKdw256_Casc3Seg_out_v20`, `AesGcmKdw256.Casc3Seg.out_v20_dd`, `AesGcmKdw256_Casc3Seg_out_v21`, `AesGcmKdw256.Casc3Seg.out_v21_dd`, `AesGcmKdw256_Casc3Seg_out_v22`, `AesGcmKdw256.Casc3Seg.out_v22_dd`, `AesGcmKdw256_Casc3Seg_out_v23`, `AesGcmKdw256.Casc3Seg.out_v23_dd`, `AesGcmKdw256_Casc3Seg_out_v24`, `AesGcmKdw256.Casc3Seg.out_v24_dd`, `AesGcmKdw256_Casc3Seg_out_v25`, `AesGcmKdw256.Casc3Seg.out_v25_dd`, `AesGcmKdw256_Casc3Seg_out_v29`, `AesGcmKdw256.Casc3Seg.out_v29_dd`, `AesGcmKdw256_Casc3Seg_out_v30`, `AesGcmKdw256.Casc3Seg.out_v30_dd`, `AesGcmKdw256_Casc3Seg_out_v31`, `AesGcmKdw256.Casc3Seg.out_v31_dd`, `AesGcmKdw256_Casc3Seg_out_v4`, `AesGcmKdw256.Casc3Seg.out_v4_dd`, `AesGcmKdw256_Casc3Seg_out_v5`, `AesGcmKdw256.Casc3Seg.out_v5_dd`, `AesGcmKdw256_Casc3Seg_out_v6`, `AesGcmKdw256.Casc3Seg.out_v6_dd`, `AesGcmKdw256_Casc3Seg_out_v7`, `AesGcmKdw256.Casc3Seg.out_v7_dd`, `AesGcmKdw256_Casc3Seg_out_v9`, `AesGcmKdw256.Casc3Seg.out_v9_dd`, `AesGcmKdw256_Casc4Seg_agree`, `AesGcmKdw256.Casc4Seg.agree_dd`, `AesGcmKdw256_Casc4Seg_out_flags`, `AesGcmKdw256.Casc4Seg.out_flags_dd`, `AesGcmKdw256_Casc4Seg_out_mem`, `AesGcmKdw256.Casc4Seg.out_mem_dd`, `AesGcmKdw256_Casc4Seg_out_v1`, `AesGcmKdw256_Casc4Seg_out_v12`, `AesGcmKdw256.Casc4Seg.out_v12_dd`, `AesGcmKdw256_Casc4Seg_out_v16`, `AesGcmKdw256.Casc4Seg.out_v16_dd`, `AesGcmKdw256_Casc4Seg_out_v17`, `AesGcmKdw256.Casc4Seg.out_v17_dd`, `AesGcmKdw256_Casc4Seg_out_v18`, `AesGcmKdw256.Casc4Seg.out_v18_dd`, `AesGcmKdw256_Casc4Seg_out_v19`, `AesGcmKdw256.Casc4Seg.out_v19_dd`, `AesGcmKdw256.Casc4Seg.out_v1_dd`, `AesGcmKdw256_Casc4Seg_out_v20`, `AesGcmKdw256.Casc4Seg.out_v20_dd`, `AesGcmKdw256_Casc4Seg_out_v21`, `AesGcmKdw256.Casc4Seg.out_v21_dd`, `AesGcmKdw256_Casc4Seg_out_v22`, `AesGcmKdw256.Casc4Seg.out_v22_dd`, `AesGcmKdw256_Casc4Seg_out_v23`, `AesGcmKdw256.Casc4Seg.out_v23_dd`, `AesGcmKdw256_Casc4Seg_out_v24`, `AesGcmKdw256.Casc4Seg.out_v24_dd`, `AesGcmKdw256_Casc4Seg_out_v25`, `AesGcmKdw256.Casc4Seg.out_v25_dd`, `AesGcmKdw256_Casc4Seg_out_v29`, `AesGcmKdw256.Casc4Seg.out_v29_dd`, `AesGcmKdw256_Casc4Seg_out_v30`, `AesGcmKdw256.Casc4Seg.out_v30_dd`, `AesGcmKdw256_Casc4Seg_out_v31`, `AesGcmKdw256.Casc4Seg.out_v31_dd`, `AesGcmKdw256_Casc4Seg_out_v5`, `AesGcmKdw256.Casc4Seg.out_v5_dd`, `AesGcmKdw256_Casc4Seg_out_v6`, `AesGcmKdw256.Casc4Seg.out_v6_dd`, `AesGcmKdw256_Casc4Seg_out_v7`, `AesGcmKdw256.Casc4Seg.out_v7_dd`, `AesGcmKdw256_Casc4Seg_out_v9`, `AesGcmKdw256.Casc4Seg.out_v9_dd`, `AesGcmKdw256_Casc5Seg_agree`, `AesGcmKdw256.Casc5Seg.agree_dd`, `AesGcmKdw256_Casc5Seg_out_flags`, `AesGcmKdw256.Casc5Seg.out_flags_dd`, `AesGcmKdw256_Casc5Seg_out_mem`, `AesGcmKdw256.Casc5Seg.out_mem_dd`, `AesGcmKdw256_Casc5Seg_out_v1`, `AesGcmKdw256_Casc5Seg_out_v12`, `AesGcmKdw256.Casc5Seg.out_v12_dd`, `AesGcmKdw256_Casc5Seg_out_v16`, `AesGcmKdw256.Casc5Seg.out_v16_dd`, `AesGcmKdw256_Casc5Seg_out_v17`, `AesGcmKdw256.Casc5Seg.out_v17_dd`, `AesGcmKdw256_Casc5Seg_out_v18`, `AesGcmKdw256.Casc5Seg.out_v18_dd`, `AesGcmKdw256_Casc5Seg_out_v19`, `AesGcmKdw256.Casc5Seg.out_v19_dd`, `AesGcmKdw256.Casc5Seg.out_v1_dd`, `AesGcmKdw256_Casc5Seg_out_v20`, `AesGcmKdw256.Casc5Seg.out_v20_dd`, `AesGcmKdw256_Casc5Seg_out_v21`, `AesGcmKdw256.Casc5Seg.out_v21_dd`, `AesGcmKdw256_Casc5Seg_out_v22`, `AesGcmKdw256.Casc5Seg.out_v22_dd`, `AesGcmKdw256_Casc5Seg_out_v23`, `AesGcmKdw256.Casc5Seg.out_v23_dd`, `AesGcmKdw256_Casc5Seg_out_v24`, `AesGcmKdw256.Casc5Seg.out_v24_dd`, `AesGcmKdw256_Casc5Seg_out_v25`, `AesGcmKdw256.Casc5Seg.out_v25_dd`, `AesGcmKdw256_Casc5Seg_out_v29`, `AesGcmKdw256.Casc5Seg.out_v29_dd`, `AesGcmKdw256_Casc5Seg_out_v30`, `AesGcmKdw256.Casc5Seg.out_v30_dd`, `AesGcmKdw256_Casc5Seg_out_v31`, `AesGcmKdw256.Casc5Seg.out_v31_dd`, `AesGcmKdw256_Casc5Seg_out_v6`, `AesGcmKdw256.Casc5Seg.out_v6_dd`, `AesGcmKdw256_Casc5Seg_out_v7`, `AesGcmKdw256.Casc5Seg.out_v7_dd`, `AesGcmKdw256_Casc5Seg_out_v9`, `AesGcmKdw256.Casc5Seg.out_v9_dd`, `AesGcmKdw256_Casc6Seg_agree`, `AesGcmKdw256.Casc6Seg.agree_dd`, `AesGcmKdw256_Casc6Seg_out_flags`, `AesGcmKdw256.Casc6Seg.out_flags_dd`, `AesGcmKdw256_Casc6Seg_out_mem`, `AesGcmKdw256.Casc6Seg.out_mem_dd`, `AesGcmKdw256_Casc6Seg_out_v1`, `AesGcmKdw256_Casc6Seg_out_v12`, `AesGcmKdw256.Casc6Seg.out_v12_dd`, `AesGcmKdw256_Casc6Seg_out_v16`, `AesGcmKdw256.Casc6Seg.out_v16_dd`, `AesGcmKdw256_Casc6Seg_out_v17`, `AesGcmKdw256.Casc6Seg.out_v17_dd`, `AesGcmKdw256_Casc6Seg_out_v18`, `AesGcmKdw256.Casc6Seg.out_v18_dd`, `AesGcmKdw256_Casc6Seg_out_v19`, `AesGcmKdw256.Casc6Seg.out_v19_dd`, `AesGcmKdw256.Casc6Seg.out_v1_dd`, `AesGcmKdw256_Casc6Seg_out_v20`, `AesGcmKdw256.Casc6Seg.out_v20_dd`, `AesGcmKdw256_Casc6Seg_out_v21`, `AesGcmKdw256.Casc6Seg.out_v21_dd`, `AesGcmKdw256_Casc6Seg_out_v22`, `AesGcmKdw256.Casc6Seg.out_v22_dd`, `AesGcmKdw256_Casc6Seg_out_v23`, `AesGcmKdw256.Casc6Seg.out_v23_dd`, `AesGcmKdw256_Casc6Seg_out_v24`, `AesGcmKdw256.Casc6Seg.out_v24_dd`, `AesGcmKdw256_Casc6Seg_out_v25`, `AesGcmKdw256.Casc6Seg.out_v25_dd`, `AesGcmKdw256_Casc6Seg_out_v29`, `AesGcmKdw256.Casc6Seg.out_v29_dd`, `AesGcmKdw256_Casc6Seg_out_v30`, `AesGcmKdw256.Casc6Seg.out_v30_dd`, `AesGcmKdw256_Casc6Seg_out_v31`, `AesGcmKdw256.Casc6Seg.out_v31_dd`, `AesGcmKdw256_Casc6Seg_out_v7`, `AesGcmKdw256.Casc6Seg.out_v7_dd`, `AesGcmKdw256_Casc6Seg_out_v9`, `AesGcmKdw256.Casc6Seg.out_v9_dd`, `AesGcmKdw256_HeadSeg_out_flags`, `AesGcmKdw256.HeadSeg.out_flags_dd`, `AesGcmKdw256_HeadSeg_out_x0`, `AesGcmKdw256.HeadSeg.out_x0_dd`, `AesGcmKdw256_HeadSeg_out_x1`, `AesGcmKdw256_HeadSeg_out_x10`, `AesGcmKdw256.HeadSeg.out_x10_dd`, `AesGcmKdw256_HeadSeg_out_x16`, `AesGcmKdw256.HeadSeg.out_x16_dd`, `AesGcmKdw256.HeadSeg.out_x1_dd`, `AesGcmKdw256_HeadSeg_out_x2`, `AesGcmKdw256.HeadSeg.out_x2_dd`, `AesGcmKdw256_HeadSeg_out_x3`, `AesGcmKdw256.HeadSeg.out_x3_dd`, `AesGcmKdw256_HeadSeg_out_x4`, `AesGcmKdw256.HeadSeg.out_x4_dd`, `AesGcmKdw256_HeadSeg_out_x5`, `AesGcmKdw256.HeadSeg.out_x5_dd`, `AesGcmKdw256_HeadSeg_out_x8`, `AesGcmKdw256.HeadSeg.out_x8_dd`, `AesGcmKdw256_HeadSeg_out_x9`, `AesGcmKdw256.HeadSeg.out_x9_dd`, `AesGcmKdw256_TStartSeg_agree`, `AesGcmKdw256.TStartSeg.agree_dd`, `AesGcmKdw256_TStartSeg_out_flags`, `AesGcmKdw256.TStartSeg.out_flags_dd`, `AesGcmKdw256_TStartSeg_out_mem`, `AesGcmKdw256.TStartSeg.out_mem_dd`, `AesGcmKdw256_TStartSeg_out_v1`, `AesGcmKdw256_TStartSeg_out_v12`, `AesGcmKdw256.TStartSeg.out_v12_dd`, `AesGcmKdw256_TStartSeg_out_v16`, `AesGcmKdw256.TStartSeg.out_v16_dd`, `AesGcmKdw256.TStartSeg.out_v1_dd`, `AesGcmKdw256_TStartSeg_out_v2`, `AesGcmKdw256_TStartSeg_out_v20`, `AesGcmKdw256.TStartSeg.out_v20_dd`, `AesGcmKdw256_TStartSeg_out_v21`, `AesGcmKdw256.TStartSeg.out_v21_dd`, `AesGcmKdw256_TStartSeg_out_v22`, `AesGcmKdw256.TStartSeg.out_v22_dd`, `AesGcmKdw256_TStartSeg_out_v23`, `AesGcmKdw256.TStartSeg.out_v23_dd`, `AesGcmKdw256_TStartSeg_out_v24`, `AesGcmKdw256.TStartSeg.out_v24_dd`, `AesGcmKdw256_TStartSeg_out_v25`, `AesGcmKdw256.TStartSeg.out_v25_dd`, `AesGcmKdw256_TStartSeg_out_v29`, `AesGcmKdw256.TStartSeg.out_v29_dd`, `AesGcmKdw256.TStartSeg.out_v2_dd`, `AesGcmKdw256_TStartSeg_out_v3`, `AesGcmKdw256_TStartSeg_out_v30`, `AesGcmKdw256.TStartSeg.out_v30_dd`, `AesGcmKdw256_TStartSeg_out_v31`, `AesGcmKdw256.TStartSeg.out_v31_dd`, `AesGcmKdw256.TStartSeg.out_v3_dd`, `AesGcmKdw256_TStartSeg_out_v4`, `AesGcmKdw256.TStartSeg.out_v4_dd`, `AesGcmKdw256_TStartSeg_out_v5`, `AesGcmKdw256.TStartSeg.out_v5_dd`, `AesGcmKdw256_TStartSeg_out_v6`, `AesGcmKdw256.TStartSeg.out_v6_dd`, `AesGcmKdw256_TStartSeg_out_v7`, `AesGcmKdw256.TStartSeg.out_v7_dd`, `AesGcmKdw256_TStartSeg_out_v9`, `AesGcmKdw256.TStartSeg.out_v9_dd`, `AesGcmKdw256_TStartSeg_out_x0`, `AesGcmKdw256.TStartSeg.out_x0_dd`, `AesGcmKdw256_TStartSeg_out_x5`, `AesGcmKdw256.TStartSeg.out_x5_dd`, `AesGcmKdw256_aes10_gctr`, `AesGcmKdw256.aes10_gctr_dd`, `AesGcmKdw256_after_loop`, `AesGcmKdw256.after_loop_dd`, `AesGcmKdw256_at_of_load`, `AesGcmKdw256.at_of_load_dd`, `AesGcmKdw256_br_f2c`, `AesGcmKdw256.br_f2c_dd`, `AesGcmKdw256_br_f5c`, `AesGcmKdw256.br_f5c_dd`, `AesGcmKdw256_br_f7c`, `AesGcmKdw256.br_f7c_dd`, `AesGcmKdw256_br_f98`, `AesGcmKdw256.br_f98_dd`, `AesGcmKdw256_br_fb0`, `AesGcmKdw256.br_fb0_dd`, `AesGcmKdw256_br_fc8`, `AesGcmKdw256.br_fc8_dd`, `AesGcmKdw256_br_fd8`, `AesGcmKdw256.br_fd8_dd`, `AesGcmKdw256_casc1_step`, `AesGcmKdw256.casc1_step_dd`, `AesGcmKdw256_casc2_step`, `AesGcmKdw256.casc2_step_dd`, `AesGcmKdw256_casc3_step`, `AesGcmKdw256.casc3_step_dd`, `AesGcmKdw256_casc4_step`, `AesGcmKdw256.casc4_step_dd`, `AesGcmKdw256_casc5_step`, `AesGcmKdw256.casc5_step_dd`, `AesGcmKdw256_casc6_step`, `AesGcmKdw256.casc6_step_dd`, `AesGcmKdw256_casc7_step`, `AesGcmKdw256.casc7_step_dd`, `AesGcmKdw256_casc_cond`, `AesGcmKdw256.casc_cond_dd`, `AesGcmKdw256_casc_to_c`, `AesGcmKdw256.casc_to_c_dd`, `AesGcmKdw256_casc_to_s`, `AesGcmKdw256.casc_to_s_dd`, `AesGcmKdw256_chainBody`, `AesGcmKdw256.chainBody_dd`, `AesGcmKdw256_chainTail`, `AesGcmKdw256.chainTail_dd`, `AesGcmKdw256_ctrBlk_bytes`, `AesGcmKdw256.ctrBlk_bytes_dd`, `AesGcmKdw256_ext8_self`, `AesGcmKdw256.ext8_self_dd`, `AesGcmKdw256_fin_step`, `AesGcmKdw256.fin_step_dd`, `AesGcmKdw256_front_run`, `AesGcmKdw256.front_run_dd`, `AesGcmKdw256_goCasc1`, `AesGcmKdw256.goCasc1_dd`, `AesGcmKdw256_goCasc2`, `AesGcmKdw256.goCasc2_dd`, `AesGcmKdw256_goCasc3`, `AesGcmKdw256.goCasc3_dd`, `AesGcmKdw256_goCasc4`, `AesGcmKdw256.goCasc4_dd`, `AesGcmKdw256_goCasc5`, `AesGcmKdw256.goCasc5_dd`, `AesGcmKdw256_goCasc6`, `AesGcmKdw256.goCasc6_dd`, `AesGcmKdw256_goTStart`, `AesGcmKdw256.goTStart_dd`, `AesGcmKdw256_head_aes`, `AesGcmKdw256.head_aes_dd`, `AesGcmKdw256_head_misc`, `AesGcmKdw256.head_misc_dd`, `AesGcmKdw256_head_x`, `AesGcmKdw256.head_x_dd`, `AesGcmKdw256_in_block`, `AesGcmKdw256.in_block_dd`, `AesGcmKdw256_ks_of_tail`, `AesGcmKdw256.ks_of_tail_dd`, `AesGcmKdw256_load_ptrs`, `AesGcmKdw256.load_ptrs_dd`, `AesGcmKdw256_main_nonempty`, `AesGcmKdw256.main_nonempty_dd`, `AesGcmKdw256_out_of_ks`, `AesGcmKdw256.out_of_ks_dd`, `AesGcmKdw256_reachHead`, `AesGcmKdw256.reachHead_dd`, `AesGcmKdw256_rev64_ext8`, `AesGcmKdw256.rev64_ext8_dd`, `AesGcmKdw256_run_mid`, `AesGcmKdw256.run_mid_dd`, `AesGcmKdw256_seg_ghash`, `AesGcmKdw256.seg_ghash_dd`, `AesGcmKdw256_tab_read`, `AesGcmKdw256.tab_read_dd`, `AesGcmKdw256_tail_run_nl`, `AesGcmKdw256.tail_run_nl_dd`, `AesGcmKdw256_tstart_step`, `AesGcmKdw256.tstart_step_dd`, `AesGcmKdw_Casc1Seg_agree`, `AesGcmKdw.Casc1Seg.agree_dd`, `AesGcmKdw_Casc1Seg_out_flags`, `AesGcmKdw.Casc1Seg.out_flags_dd`, `AesGcmKdw_Casc1Seg_out_mem`, `AesGcmKdw.Casc1Seg.out_mem_dd`, `AesGcmKdw_Casc1Seg_out_v1`, `AesGcmKdw_Casc1Seg_out_v12`, `AesGcmKdw.Casc1Seg.out_v12_dd`, `AesGcmKdw_Casc1Seg_out_v16`, `AesGcmKdw.Casc1Seg.out_v16_dd`, `AesGcmKdw_Casc1Seg_out_v17`, `AesGcmKdw.Casc1Seg.out_v17_dd`, `AesGcmKdw_Casc1Seg_out_v18`, `AesGcmKdw.Casc1Seg.out_v18_dd`, `AesGcmKdw_Casc1Seg_out_v19`, `AesGcmKdw.Casc1Seg.out_v19_dd`, `AesGcmKdw.Casc1Seg.out_v1_dd`, `AesGcmKdw_Casc1Seg_out_v2`, `AesGcmKdw_Casc1Seg_out_v20`, `AesGcmKdw.Casc1Seg.out_v20_dd`, `AesGcmKdw_Casc1Seg_out_v21`, `AesGcmKdw.Casc1Seg.out_v21_dd`, `AesGcmKdw_Casc1Seg_out_v22`, `AesGcmKdw.Casc1Seg.out_v22_dd`, `AesGcmKdw_Casc1Seg_out_v23`, `AesGcmKdw.Casc1Seg.out_v23_dd`, `AesGcmKdw_Casc1Seg_out_v24`, `AesGcmKdw.Casc1Seg.out_v24_dd`, `AesGcmKdw_Casc1Seg_out_v25`, `AesGcmKdw.Casc1Seg.out_v25_dd`, `AesGcmKdw_Casc1Seg_out_v29`, `AesGcmKdw.Casc1Seg.out_v29_dd`, `AesGcmKdw.Casc1Seg.out_v2_dd`, `AesGcmKdw_Casc1Seg_out_v3`, `AesGcmKdw_Casc1Seg_out_v30`, `AesGcmKdw.Casc1Seg.out_v30_dd`, `AesGcmKdw_Casc1Seg_out_v31`, `AesGcmKdw.Casc1Seg.out_v31_dd`, `AesGcmKdw.Casc1Seg.out_v3_dd`, `AesGcmKdw_Casc1Seg_out_v4`, `AesGcmKdw.Casc1Seg.out_v4_dd`, `AesGcmKdw_Casc1Seg_out_v5`, `AesGcmKdw.Casc1Seg.out_v5_dd`, `AesGcmKdw_Casc1Seg_out_v6`, `AesGcmKdw.Casc1Seg.out_v6_dd`, `AesGcmKdw_Casc1Seg_out_v7`, `AesGcmKdw.Casc1Seg.out_v7_dd`, `AesGcmKdw_Casc1Seg_out_v9`, `AesGcmKdw.Casc1Seg.out_v9_dd`, `AesGcmKdw_Casc2Seg_agree`, `AesGcmKdw.Casc2Seg.agree_dd`, `AesGcmKdw_Casc2Seg_out_flags`, `AesGcmKdw.Casc2Seg.out_flags_dd`, `AesGcmKdw_Casc2Seg_out_mem`, `AesGcmKdw.Casc2Seg.out_mem_dd`, `AesGcmKdw_Casc2Seg_out_v1`, `AesGcmKdw_Casc2Seg_out_v12`, `AesGcmKdw.Casc2Seg.out_v12_dd`, `AesGcmKdw_Casc2Seg_out_v16`, `AesGcmKdw.Casc2Seg.out_v16_dd`, `AesGcmKdw_Casc2Seg_out_v17`, `AesGcmKdw.Casc2Seg.out_v17_dd`, `AesGcmKdw_Casc2Seg_out_v18`, `AesGcmKdw.Casc2Seg.out_v18_dd`, `AesGcmKdw_Casc2Seg_out_v19`, `AesGcmKdw.Casc2Seg.out_v19_dd`, `AesGcmKdw.Casc2Seg.out_v1_dd`, `AesGcmKdw_Casc2Seg_out_v20`, `AesGcmKdw.Casc2Seg.out_v20_dd`, `AesGcmKdw_Casc2Seg_out_v21`, `AesGcmKdw.Casc2Seg.out_v21_dd`, `AesGcmKdw_Casc2Seg_out_v22`, `AesGcmKdw.Casc2Seg.out_v22_dd`, `AesGcmKdw_Casc2Seg_out_v23`, `AesGcmKdw.Casc2Seg.out_v23_dd`, `AesGcmKdw_Casc2Seg_out_v24`, `AesGcmKdw.Casc2Seg.out_v24_dd`, `AesGcmKdw_Casc2Seg_out_v25`, `AesGcmKdw.Casc2Seg.out_v25_dd`, `AesGcmKdw_Casc2Seg_out_v29`, `AesGcmKdw.Casc2Seg.out_v29_dd`, `AesGcmKdw_Casc2Seg_out_v3`, `AesGcmKdw_Casc2Seg_out_v30`, `AesGcmKdw.Casc2Seg.out_v30_dd`, `AesGcmKdw_Casc2Seg_out_v31`, `AesGcmKdw.Casc2Seg.out_v31_dd`, `AesGcmKdw.Casc2Seg.out_v3_dd`, `AesGcmKdw_Casc2Seg_out_v4`, `AesGcmKdw.Casc2Seg.out_v4_dd`, `AesGcmKdw_Casc2Seg_out_v5`, `AesGcmKdw.Casc2Seg.out_v5_dd`, `AesGcmKdw_Casc2Seg_out_v6`, `AesGcmKdw.Casc2Seg.out_v6_dd`, `AesGcmKdw_Casc2Seg_out_v7`, `AesGcmKdw.Casc2Seg.out_v7_dd`, `AesGcmKdw_Casc2Seg_out_v9`, `AesGcmKdw.Casc2Seg.out_v9_dd`, `AesGcmKdw_Casc3Seg_agree`, `AesGcmKdw.Casc3Seg.agree_dd`, `AesGcmKdw_Casc3Seg_out_flags`, `AesGcmKdw.Casc3Seg.out_flags_dd`, `AesGcmKdw_Casc3Seg_out_mem`, `AesGcmKdw.Casc3Seg.out_mem_dd`, `AesGcmKdw_Casc3Seg_out_v1`, `AesGcmKdw_Casc3Seg_out_v12`, `AesGcmKdw.Casc3Seg.out_v12_dd`, `AesGcmKdw_Casc3Seg_out_v16`, `AesGcmKdw.Casc3Seg.out_v16_dd`, `AesGcmKdw_Casc3Seg_out_v17`, `AesGcmKdw.Casc3Seg.out_v17_dd`, `AesGcmKdw_Casc3Seg_out_v18`, `AesGcmKdw.Casc3Seg.out_v18_dd`, `AesGcmKdw_Casc3Seg_out_v19`, `AesGcmKdw.Casc3Seg.out_v19_dd`, `AesGcmKdw.Casc3Seg.out_v1_dd`, `AesGcmKdw_Casc3Seg_out_v20`, `AesGcmKdw.Casc3Seg.out_v20_dd`, `AesGcmKdw_Casc3Seg_out_v21`, `AesGcmKdw.Casc3Seg.out_v21_dd`, `AesGcmKdw_Casc3Seg_out_v22`, `AesGcmKdw.Casc3Seg.out_v22_dd`, `AesGcmKdw_Casc3Seg_out_v23`, `AesGcmKdw.Casc3Seg.out_v23_dd`, `AesGcmKdw_Casc3Seg_out_v24`, `AesGcmKdw.Casc3Seg.out_v24_dd`, `AesGcmKdw_Casc3Seg_out_v25`, `AesGcmKdw.Casc3Seg.out_v25_dd`, `AesGcmKdw_Casc3Seg_out_v29`, `AesGcmKdw.Casc3Seg.out_v29_dd`, `AesGcmKdw_Casc3Seg_out_v30`, `AesGcmKdw.Casc3Seg.out_v30_dd`, `AesGcmKdw_Casc3Seg_out_v31`, `AesGcmKdw.Casc3Seg.out_v31_dd`, `AesGcmKdw_Casc3Seg_out_v4`, `AesGcmKdw.Casc3Seg.out_v4_dd`, `AesGcmKdw_Casc3Seg_out_v5`, `AesGcmKdw.Casc3Seg.out_v5_dd`, `AesGcmKdw_Casc3Seg_out_v6`, `AesGcmKdw.Casc3Seg.out_v6_dd`, `AesGcmKdw_Casc3Seg_out_v7`, `AesGcmKdw.Casc3Seg.out_v7_dd`, `AesGcmKdw_Casc3Seg_out_v9`, `AesGcmKdw.Casc3Seg.out_v9_dd`, `AesGcmKdw_Casc4Seg_agree`, `AesGcmKdw.Casc4Seg.agree_dd`, `AesGcmKdw_Casc4Seg_out_flags`, `AesGcmKdw.Casc4Seg.out_flags_dd`, `AesGcmKdw_Casc4Seg_out_mem`, `AesGcmKdw.Casc4Seg.out_mem_dd`, `AesGcmKdw_Casc4Seg_out_v1`, `AesGcmKdw_Casc4Seg_out_v12`, `AesGcmKdw.Casc4Seg.out_v12_dd`, `AesGcmKdw_Casc4Seg_out_v16`, `AesGcmKdw.Casc4Seg.out_v16_dd`, `AesGcmKdw_Casc4Seg_out_v17`, `AesGcmKdw.Casc4Seg.out_v17_dd`, `AesGcmKdw_Casc4Seg_out_v18`, `AesGcmKdw.Casc4Seg.out_v18_dd`, `AesGcmKdw_Casc4Seg_out_v19`, `AesGcmKdw.Casc4Seg.out_v19_dd`, `AesGcmKdw.Casc4Seg.out_v1_dd`, `AesGcmKdw_Casc4Seg_out_v20`, `AesGcmKdw.Casc4Seg.out_v20_dd`, `AesGcmKdw_Casc4Seg_out_v21`, `AesGcmKdw.Casc4Seg.out_v21_dd`, `AesGcmKdw_Casc4Seg_out_v22`, `AesGcmKdw.Casc4Seg.out_v22_dd`, `AesGcmKdw_Casc4Seg_out_v23`, `AesGcmKdw.Casc4Seg.out_v23_dd`, `AesGcmKdw_Casc4Seg_out_v24`, `AesGcmKdw.Casc4Seg.out_v24_dd`, `AesGcmKdw_Casc4Seg_out_v25`, `AesGcmKdw.Casc4Seg.out_v25_dd`, `AesGcmKdw_Casc4Seg_out_v29`, `AesGcmKdw.Casc4Seg.out_v29_dd`, `AesGcmKdw_Casc4Seg_out_v30`, `AesGcmKdw.Casc4Seg.out_v30_dd`, `AesGcmKdw_Casc4Seg_out_v31`, `AesGcmKdw.Casc4Seg.out_v31_dd`, `AesGcmKdw_Casc4Seg_out_v5`, `AesGcmKdw.Casc4Seg.out_v5_dd`, `AesGcmKdw_Casc4Seg_out_v6`, `AesGcmKdw.Casc4Seg.out_v6_dd`, `AesGcmKdw_Casc4Seg_out_v7`, `AesGcmKdw.Casc4Seg.out_v7_dd`, `AesGcmKdw_Casc4Seg_out_v9`, `AesGcmKdw.Casc4Seg.out_v9_dd`, `AesGcmKdw_Casc5Seg_agree`, `AesGcmKdw.Casc5Seg.agree_dd`, `AesGcmKdw_Casc5Seg_out_flags`, `AesGcmKdw.Casc5Seg.out_flags_dd`, `AesGcmKdw_Casc5Seg_out_mem`, `AesGcmKdw.Casc5Seg.out_mem_dd`, `AesGcmKdw_Casc5Seg_out_v1`, `AesGcmKdw_Casc5Seg_out_v12`, `AesGcmKdw.Casc5Seg.out_v12_dd`, `AesGcmKdw_Casc5Seg_out_v16`, `AesGcmKdw.Casc5Seg.out_v16_dd`, `AesGcmKdw_Casc5Seg_out_v17`, `AesGcmKdw.Casc5Seg.out_v17_dd`, `AesGcmKdw_Casc5Seg_out_v18`, `AesGcmKdw.Casc5Seg.out_v18_dd`, `AesGcmKdw_Casc5Seg_out_v19`, `AesGcmKdw.Casc5Seg.out_v19_dd`, `AesGcmKdw.Casc5Seg.out_v1_dd`, `AesGcmKdw_Casc5Seg_out_v20`, `AesGcmKdw.Casc5Seg.out_v20_dd`, `AesGcmKdw_Casc5Seg_out_v21`, `AesGcmKdw.Casc5Seg.out_v21_dd`, `AesGcmKdw_Casc5Seg_out_v22`, `AesGcmKdw.Casc5Seg.out_v22_dd`, `AesGcmKdw_Casc5Seg_out_v23`, `AesGcmKdw.Casc5Seg.out_v23_dd`, `AesGcmKdw_Casc5Seg_out_v24`, `AesGcmKdw.Casc5Seg.out_v24_dd`, `AesGcmKdw_Casc5Seg_out_v25`, `AesGcmKdw.Casc5Seg.out_v25_dd`, `AesGcmKdw_Casc5Seg_out_v29`, `AesGcmKdw.Casc5Seg.out_v29_dd`, `AesGcmKdw_Casc5Seg_out_v30`, `AesGcmKdw.Casc5Seg.out_v30_dd`, `AesGcmKdw_Casc5Seg_out_v31`, `AesGcmKdw.Casc5Seg.out_v31_dd`, `AesGcmKdw_Casc5Seg_out_v6`, `AesGcmKdw.Casc5Seg.out_v6_dd`, `AesGcmKdw_Casc5Seg_out_v7`, `AesGcmKdw.Casc5Seg.out_v7_dd`, `AesGcmKdw_Casc5Seg_out_v9`, `AesGcmKdw.Casc5Seg.out_v9_dd`, `AesGcmKdw_Casc6Seg_agree`, `AesGcmKdw.Casc6Seg.agree_dd`, `AesGcmKdw_Casc6Seg_out_flags`, `AesGcmKdw.Casc6Seg.out_flags_dd`, `AesGcmKdw_Casc6Seg_out_mem`, `AesGcmKdw.Casc6Seg.out_mem_dd`, `AesGcmKdw_Casc6Seg_out_v1`, `AesGcmKdw_Casc6Seg_out_v12`, `AesGcmKdw.Casc6Seg.out_v12_dd`, `AesGcmKdw_Casc6Seg_out_v16`, `AesGcmKdw.Casc6Seg.out_v16_dd`, `AesGcmKdw_Casc6Seg_out_v17`, `AesGcmKdw.Casc6Seg.out_v17_dd`, `AesGcmKdw_Casc6Seg_out_v18`, `AesGcmKdw.Casc6Seg.out_v18_dd`, `AesGcmKdw_Casc6Seg_out_v19`, `AesGcmKdw.Casc6Seg.out_v19_dd`, `AesGcmKdw.Casc6Seg.out_v1_dd`, `AesGcmKdw_Casc6Seg_out_v20`, `AesGcmKdw.Casc6Seg.out_v20_dd`, `AesGcmKdw_Casc6Seg_out_v21`, `AesGcmKdw.Casc6Seg.out_v21_dd`, `AesGcmKdw_Casc6Seg_out_v22`, `AesGcmKdw.Casc6Seg.out_v22_dd`, `AesGcmKdw_Casc6Seg_out_v23`, `AesGcmKdw.Casc6Seg.out_v23_dd`, `AesGcmKdw_Casc6Seg_out_v24`, `AesGcmKdw.Casc6Seg.out_v24_dd`, `AesGcmKdw_Casc6Seg_out_v25`, `AesGcmKdw.Casc6Seg.out_v25_dd`, `AesGcmKdw_Casc6Seg_out_v29`, `AesGcmKdw.Casc6Seg.out_v29_dd`, `AesGcmKdw_Casc6Seg_out_v30`, `AesGcmKdw.Casc6Seg.out_v30_dd`, `AesGcmKdw_Casc6Seg_out_v31`, `AesGcmKdw.Casc6Seg.out_v31_dd`, `AesGcmKdw_Casc6Seg_out_v7`, `AesGcmKdw.Casc6Seg.out_v7_dd`, `AesGcmKdw_Casc6Seg_out_v9`, `AesGcmKdw.Casc6Seg.out_v9_dd`, `AesGcmKdw_TStartSeg_agree`, `AesGcmKdw.TStartSeg.agree_dd`, `AesGcmKdw_TStartSeg_out_flags`, `AesGcmKdw.TStartSeg.out_flags_dd`, `AesGcmKdw_TStartSeg_out_mem`, `AesGcmKdw.TStartSeg.out_mem_dd`, `AesGcmKdw_TStartSeg_out_v1`, `AesGcmKdw_TStartSeg_out_v12`, `AesGcmKdw.TStartSeg.out_v12_dd`, `AesGcmKdw_TStartSeg_out_v16`, `AesGcmKdw.TStartSeg.out_v16_dd`, `AesGcmKdw.TStartSeg.out_v1_dd`, `AesGcmKdw_TStartSeg_out_v2`, `AesGcmKdw_TStartSeg_out_v20`, `AesGcmKdw.TStartSeg.out_v20_dd`, `AesGcmKdw_TStartSeg_out_v21`, `AesGcmKdw.TStartSeg.out_v21_dd`, `AesGcmKdw_TStartSeg_out_v22`, `AesGcmKdw.TStartSeg.out_v22_dd`, `AesGcmKdw_TStartSeg_out_v23`, `AesGcmKdw.TStartSeg.out_v23_dd`, `AesGcmKdw_TStartSeg_out_v24`, `AesGcmKdw.TStartSeg.out_v24_dd`, `AesGcmKdw_TStartSeg_out_v25`, `AesGcmKdw.TStartSeg.out_v25_dd`, `AesGcmKdw_TStartSeg_out_v29`, `AesGcmKdw.TStartSeg.out_v29_dd`, `AesGcmKdw.TStartSeg.out_v2_dd`, `AesGcmKdw_TStartSeg_out_v3`, `AesGcmKdw_TStartSeg_out_v30`, `AesGcmKdw.TStartSeg.out_v30_dd`, `AesGcmKdw_TStartSeg_out_v31`, `AesGcmKdw.TStartSeg.out_v31_dd`, `AesGcmKdw.TStartSeg.out_v3_dd`, `AesGcmKdw_TStartSeg_out_v4`, `AesGcmKdw.TStartSeg.out_v4_dd`, `AesGcmKdw_TStartSeg_out_v5`, `AesGcmKdw.TStartSeg.out_v5_dd`, `AesGcmKdw_TStartSeg_out_v6`, `AesGcmKdw.TStartSeg.out_v6_dd`, `AesGcmKdw_TStartSeg_out_v7`, `AesGcmKdw.TStartSeg.out_v7_dd`, `AesGcmKdw_TStartSeg_out_v9`, `AesGcmKdw.TStartSeg.out_v9_dd`, `AesGcmKdw_TStartSeg_out_x0`, `AesGcmKdw.TStartSeg.out_x0_dd`, `AesGcmKdw_TStartSeg_out_x5`, `AesGcmKdw.TStartSeg.out_x5_dd`, `AesGcmKdw_aes10_gctr`, `AesGcmKdw.aes10_gctr_dd`, `AesGcmKdw_after_loop`, `AesGcmKdw.after_loop_dd`, `AesGcmKdw_at_of_load`, `AesGcmKdw.at_of_load_dd`, `AesGcmKdw_casc1_step`, `AesGcmKdw.casc1_step_dd`, `AesGcmKdw_casc2_step`, `AesGcmKdw.casc2_step_dd`, `AesGcmKdw_casc3_step`, `AesGcmKdw.casc3_step_dd`, `AesGcmKdw_casc4_step`, `AesGcmKdw.casc4_step_dd`, `AesGcmKdw_casc5_step`, `AesGcmKdw.casc5_step_dd`, `AesGcmKdw_casc6_step`, `AesGcmKdw.casc6_step_dd`, `AesGcmKdw_chainBody`, `AesGcmKdw.chainBody_dd`, `AesGcmKdw_ctrBlk_bytes`, `AesGcmKdw.ctrBlk_bytes_dd`, `AesGcmKdw_fin_step`, `AesGcmKdw.fin_step_dd`, `AesGcmKdw_front_run`, `AesGcmKdw.front_run_dd`, `AesGcmKdw_loop_to_tail`, `AesGcmKdw.loop_to_tail_dd`, `AesGcmKdw_out_of_ks`, `AesGcmKdw.out_of_ks_dd`, `AesGcmKdw_reachHead`, `AesGcmKdw.reachHead_dd`, `AesGcmKdw_run_mid`, `AesGcmKdw.run_mid_dd`, `AesGcmKdw_seg_ghash`, `AesGcmKdw.seg_ghash_dd`, `AesGcmKdw_stage1_step`, `AesGcmKdw.stage1_step_dd`, `AesGcmKdw_stage2_step`, `AesGcmKdw.stage2_step_dd`, `AesGcmKdw_stage3_step`, `AesGcmKdw.stage3_step_dd`, `AesGcmKdw_stage4_step`, `AesGcmKdw.stage4_step_dd`, `AesGcmKdw_stage5_step`, `AesGcmKdw.stage5_step_dd`, `AesGcmKdw_stage6_step`, `AesGcmKdw.stage6_step_dd`, `AesGcmKdw_stage7_step`, `AesGcmKdw.stage7_step_dd`, `AesGcmKdw_tstart_step` and `AesGcmKdw.tstart_step_dd`; the proofs of `AesGcmAllFw_Reach_done`, `AesGcmAllFw.Reach.done_dd`, `AesGcmAllFw_canRead_slice`, `AesGcmAllFw.canRead_slice_dd`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, `AesGcmKdw192_Casc1Seg_agree`, `AesGcmKdw192.Casc1Seg.agree_dd`, `AesGcmKdw192_Casc1Seg_out_flags`, `AesGcmKdw192.Casc1Seg.out_flags_dd`, `AesGcmKdw192_Casc1Seg_out_mem`, `AesGcmKdw192.Casc1Seg.out_mem_dd`, `AesGcmKdw192_Casc1Seg_out_v1`, `AesGcmKdw192_Casc1Seg_out_v12`, `AesGcmKdw192.Casc1Seg.out_v12_dd`, `AesGcmKdw192_Casc1Seg_out_v16`, `AesGcmKdw192.Casc1Seg.out_v16_dd`, `AesGcmKdw192_Casc1Seg_out_v17`, `AesGcmKdw192.Casc1Seg.out_v17_dd`, `AesGcmKdw192_Casc1Seg_out_v18`, `AesGcmKdw192.Casc1Seg.out_v18_dd`, `AesGcmKdw192_Casc1Seg_out_v19`, `AesGcmKdw192.Casc1Seg.out_v19_dd`, `AesGcmKdw192.Casc1Seg.out_v1_dd`, `AesGcmKdw192_Casc1Seg_out_v2`, `AesGcmKdw192_Casc1Seg_out_v20`, `AesGcmKdw192.Casc1Seg.out_v20_dd`, `AesGcmKdw192_Casc1Seg_out_v21`, `AesGcmKdw192.Casc1Seg.out_v21_dd`, `AesGcmKdw192_Casc1Seg_out_v22`, `AesGcmKdw192.Casc1Seg.out_v22_dd`, `AesGcmKdw192_Casc1Seg_out_v23`, `AesGcmKdw192.Casc1Seg.out_v23_dd`, `AesGcmKdw192_Casc1Seg_out_v24`, `AesGcmKdw192.Casc1Seg.out_v24_dd`, `AesGcmKdw192_Casc1Seg_out_v25`, `AesGcmKdw192.Casc1Seg.out_v25_dd`, `AesGcmKdw192_Casc1Seg_out_v29`, `AesGcmKdw192.Casc1Seg.out_v29_dd`, `AesGcmKdw192.Casc1Seg.out_v2_dd`, `AesGcmKdw192_Casc1Seg_out_v3`, `AesGcmKdw192_Casc1Seg_out_v30`, `AesGcmKdw192.Casc1Seg.out_v30_dd`, `AesGcmKdw192_Casc1Seg_out_v31`, `AesGcmKdw192.Casc1Seg.out_v31_dd`, `AesGcmKdw192.Casc1Seg.out_v3_dd`, `AesGcmKdw192_Casc1Seg_out_v4`, `AesGcmKdw192.Casc1Seg.out_v4_dd`, `AesGcmKdw192_Casc1Seg_out_v5`, `AesGcmKdw192.Casc1Seg.out_v5_dd`, `AesGcmKdw192_Casc1Seg_out_v6`, `AesGcmKdw192.Casc1Seg.out_v6_dd`, `AesGcmKdw192_Casc1Seg_out_v7`, `AesGcmKdw192.Casc1Seg.out_v7_dd`, `AesGcmKdw192_Casc1Seg_out_v9`, `AesGcmKdw192.Casc1Seg.out_v9_dd`, `AesGcmKdw192_Casc2Seg_agree`, `AesGcmKdw192.Casc2Seg.agree_dd`, `AesGcmKdw192_Casc2Seg_out_flags`, `AesGcmKdw192.Casc2Seg.out_flags_dd`, `AesGcmKdw192_Casc2Seg_out_mem`, `AesGcmKdw192.Casc2Seg.out_mem_dd`, `AesGcmKdw192_Casc2Seg_out_v1`, `AesGcmKdw192_Casc2Seg_out_v12`, `AesGcmKdw192.Casc2Seg.out_v12_dd`, `AesGcmKdw192_Casc2Seg_out_v16`, `AesGcmKdw192.Casc2Seg.out_v16_dd`, `AesGcmKdw192_Casc2Seg_out_v17`, `AesGcmKdw192.Casc2Seg.out_v17_dd`, `AesGcmKdw192_Casc2Seg_out_v18`, `AesGcmKdw192.Casc2Seg.out_v18_dd`, `AesGcmKdw192_Casc2Seg_out_v19`, `AesGcmKdw192.Casc2Seg.out_v19_dd`, `AesGcmKdw192.Casc2Seg.out_v1_dd`, `AesGcmKdw192_Casc2Seg_out_v20`, `AesGcmKdw192.Casc2Seg.out_v20_dd`, `AesGcmKdw192_Casc2Seg_out_v21`, `AesGcmKdw192.Casc2Seg.out_v21_dd`, `AesGcmKdw192_Casc2Seg_out_v22`, `AesGcmKdw192.Casc2Seg.out_v22_dd`, `AesGcmKdw192_Casc2Seg_out_v23`, `AesGcmKdw192.Casc2Seg.out_v23_dd`, `AesGcmKdw192_Casc2Seg_out_v24`, `AesGcmKdw192.Casc2Seg.out_v24_dd`, `AesGcmKdw192_Casc2Seg_out_v25`, `AesGcmKdw192.Casc2Seg.out_v25_dd`, `AesGcmKdw192_Casc2Seg_out_v29`, `AesGcmKdw192.Casc2Seg.out_v29_dd`, `AesGcmKdw192_Casc2Seg_out_v3`, `AesGcmKdw192_Casc2Seg_out_v30`, `AesGcmKdw192.Casc2Seg.out_v30_dd`, `AesGcmKdw192_Casc2Seg_out_v31`, `AesGcmKdw192.Casc2Seg.out_v31_dd`, `AesGcmKdw192.Casc2Seg.out_v3_dd`, `AesGcmKdw192_Casc2Seg_out_v4`, `AesGcmKdw192.Casc2Seg.out_v4_dd`, `AesGcmKdw192_Casc2Seg_out_v5`, `AesGcmKdw192.Casc2Seg.out_v5_dd`, `AesGcmKdw192_Casc2Seg_out_v6`, `AesGcmKdw192.Casc2Seg.out_v6_dd`, `AesGcmKdw192_Casc2Seg_out_v7`, `AesGcmKdw192.Casc2Seg.out_v7_dd`, `AesGcmKdw192_Casc2Seg_out_v9`, `AesGcmKdw192.Casc2Seg.out_v9_dd`, `AesGcmKdw192_Casc3Seg_agree`, `AesGcmKdw192.Casc3Seg.agree_dd`, `AesGcmKdw192_Casc3Seg_out_flags`, `AesGcmKdw192.Casc3Seg.out_flags_dd`, `AesGcmKdw192_Casc3Seg_out_mem`, `AesGcmKdw192.Casc3Seg.out_mem_dd`, `AesGcmKdw192_Casc3Seg_out_v1`, `AesGcmKdw192_Casc3Seg_out_v12`, `AesGcmKdw192.Casc3Seg.out_v12_dd`, `AesGcmKdw192_Casc3Seg_out_v16`, `AesGcmKdw192.Casc3Seg.out_v16_dd`, `AesGcmKdw192_Casc3Seg_out_v17`, `AesGcmKdw192.Casc3Seg.out_v17_dd`, `AesGcmKdw192_Casc3Seg_out_v18`, `AesGcmKdw192.Casc3Seg.out_v18_dd`, `AesGcmKdw192_Casc3Seg_out_v19`, `AesGcmKdw192.Casc3Seg.out_v19_dd`, `AesGcmKdw192.Casc3Seg.out_v1_dd`, `AesGcmKdw192_Casc3Seg_out_v20`, `AesGcmKdw192.Casc3Seg.out_v20_dd`, `AesGcmKdw192_Casc3Seg_out_v21`, `AesGcmKdw192.Casc3Seg.out_v21_dd`, `AesGcmKdw192_Casc3Seg_out_v22`, `AesGcmKdw192.Casc3Seg.out_v22_dd`, `AesGcmKdw192_Casc3Seg_out_v23`, `AesGcmKdw192.Casc3Seg.out_v23_dd`, `AesGcmKdw192_Casc3Seg_out_v24`, `AesGcmKdw192.Casc3Seg.out_v24_dd`, `AesGcmKdw192_Casc3Seg_out_v25`, `AesGcmKdw192.Casc3Seg.out_v25_dd`, `AesGcmKdw192_Casc3Seg_out_v29`, `AesGcmKdw192.Casc3Seg.out_v29_dd`, `AesGcmKdw192_Casc3Seg_out_v30`, `AesGcmKdw192.Casc3Seg.out_v30_dd`, `AesGcmKdw192_Casc3Seg_out_v31`, `AesGcmKdw192.Casc3Seg.out_v31_dd`, `AesGcmKdw192_Casc3Seg_out_v4`, `AesGcmKdw192.Casc3Seg.out_v4_dd`, `AesGcmKdw192_Casc3Seg_out_v5`, `AesGcmKdw192.Casc3Seg.out_v5_dd`, `AesGcmKdw192_Casc3Seg_out_v6`, `AesGcmKdw192.Casc3Seg.out_v6_dd`, `AesGcmKdw192_Casc3Seg_out_v7`, `AesGcmKdw192.Casc3Seg.out_v7_dd`, `AesGcmKdw192_Casc3Seg_out_v9`, `AesGcmKdw192.Casc3Seg.out_v9_dd`, `AesGcmKdw192_Casc4Seg_agree`, `AesGcmKdw192.Casc4Seg.agree_dd`, `AesGcmKdw192_Casc4Seg_out_flags`, `AesGcmKdw192.Casc4Seg.out_flags_dd`, `AesGcmKdw192_Casc4Seg_out_mem`, `AesGcmKdw192.Casc4Seg.out_mem_dd`, `AesGcmKdw192_Casc4Seg_out_v1`, `AesGcmKdw192_Casc4Seg_out_v12`, `AesGcmKdw192.Casc4Seg.out_v12_dd`, `AesGcmKdw192_Casc4Seg_out_v16`, `AesGcmKdw192.Casc4Seg.out_v16_dd`, `AesGcmKdw192_Casc4Seg_out_v17`, `AesGcmKdw192.Casc4Seg.out_v17_dd`, `AesGcmKdw192_Casc4Seg_out_v18`, `AesGcmKdw192.Casc4Seg.out_v18_dd`, `AesGcmKdw192_Casc4Seg_out_v19`, `AesGcmKdw192.Casc4Seg.out_v19_dd`, `AesGcmKdw192.Casc4Seg.out_v1_dd`, `AesGcmKdw192_Casc4Seg_out_v20`, `AesGcmKdw192.Casc4Seg.out_v20_dd`, `AesGcmKdw192_Casc4Seg_out_v21`, `AesGcmKdw192.Casc4Seg.out_v21_dd`, `AesGcmKdw192_Casc4Seg_out_v22`, `AesGcmKdw192.Casc4Seg.out_v22_dd`, `AesGcmKdw192_Casc4Seg_out_v23`, `AesGcmKdw192.Casc4Seg.out_v23_dd`, `AesGcmKdw192_Casc4Seg_out_v24`, `AesGcmKdw192.Casc4Seg.out_v24_dd`, `AesGcmKdw192_Casc4Seg_out_v25`, `AesGcmKdw192.Casc4Seg.out_v25_dd`, `AesGcmKdw192_Casc4Seg_out_v29`, `AesGcmKdw192.Casc4Seg.out_v29_dd`, `AesGcmKdw192_Casc4Seg_out_v30`, `AesGcmKdw192.Casc4Seg.out_v30_dd`, `AesGcmKdw192_Casc4Seg_out_v31`, `AesGcmKdw192.Casc4Seg.out_v31_dd`, `AesGcmKdw192_Casc4Seg_out_v5`, `AesGcmKdw192.Casc4Seg.out_v5_dd`, `AesGcmKdw192_Casc4Seg_out_v6`, `AesGcmKdw192.Casc4Seg.out_v6_dd`, `AesGcmKdw192_Casc4Seg_out_v7`, `AesGcmKdw192.Casc4Seg.out_v7_dd`, `AesGcmKdw192_Casc4Seg_out_v9`, `AesGcmKdw192.Casc4Seg.out_v9_dd`, `AesGcmKdw192_Casc5Seg_agree`, `AesGcmKdw192.Casc5Seg.agree_dd`, `AesGcmKdw192_Casc5Seg_out_flags`, `AesGcmKdw192.Casc5Seg.out_flags_dd`, `AesGcmKdw192_Casc5Seg_out_mem`, `AesGcmKdw192.Casc5Seg.out_mem_dd`, `AesGcmKdw192_Casc5Seg_out_v1`, `AesGcmKdw192_Casc5Seg_out_v12`, `AesGcmKdw192.Casc5Seg.out_v12_dd`, `AesGcmKdw192_Casc5Seg_out_v16`, `AesGcmKdw192.Casc5Seg.out_v16_dd`, `AesGcmKdw192_Casc5Seg_out_v17`, `AesGcmKdw192.Casc5Seg.out_v17_dd`, `AesGcmKdw192_Casc5Seg_out_v18`, `AesGcmKdw192.Casc5Seg.out_v18_dd`, `AesGcmKdw192_Casc5Seg_out_v19`, `AesGcmKdw192.Casc5Seg.out_v19_dd`, `AesGcmKdw192.Casc5Seg.out_v1_dd`, `AesGcmKdw192_Casc5Seg_out_v20`, `AesGcmKdw192.Casc5Seg.out_v20_dd`, `AesGcmKdw192_Casc5Seg_out_v21`, `AesGcmKdw192.Casc5Seg.out_v21_dd`, `AesGcmKdw192_Casc5Seg_out_v22`, `AesGcmKdw192.Casc5Seg.out_v22_dd`, `AesGcmKdw192_Casc5Seg_out_v23`, `AesGcmKdw192.Casc5Seg.out_v23_dd`, `AesGcmKdw192_Casc5Seg_out_v24`, `AesGcmKdw192.Casc5Seg.out_v24_dd`, `AesGcmKdw192_Casc5Seg_out_v25`, `AesGcmKdw192.Casc5Seg.out_v25_dd`, `AesGcmKdw192_Casc5Seg_out_v29`, `AesGcmKdw192.Casc5Seg.out_v29_dd`, `AesGcmKdw192_Casc5Seg_out_v30`, `AesGcmKdw192.Casc5Seg.out_v30_dd`, `AesGcmKdw192_Casc5Seg_out_v31`, `AesGcmKdw192.Casc5Seg.out_v31_dd`, `AesGcmKdw192_Casc5Seg_out_v6`, `AesGcmKdw192.Casc5Seg.out_v6_dd`, `AesGcmKdw192_Casc5Seg_out_v7`, `AesGcmKdw192.Casc5Seg.out_v7_dd`, `AesGcmKdw192_Casc5Seg_out_v9`, `AesGcmKdw192.Casc5Seg.out_v9_dd`, `AesGcmKdw192_Casc6Seg_agree`, `AesGcmKdw192.Casc6Seg.agree_dd`, `AesGcmKdw192_Casc6Seg_out_flags`, `AesGcmKdw192.Casc6Seg.out_flags_dd`, `AesGcmKdw192_Casc6Seg_out_mem`, `AesGcmKdw192.Casc6Seg.out_mem_dd`, `AesGcmKdw192_Casc6Seg_out_v1`, `AesGcmKdw192_Casc6Seg_out_v12`, `AesGcmKdw192.Casc6Seg.out_v12_dd`, `AesGcmKdw192_Casc6Seg_out_v16`, `AesGcmKdw192.Casc6Seg.out_v16_dd`, `AesGcmKdw192_Casc6Seg_out_v17`, `AesGcmKdw192.Casc6Seg.out_v17_dd`, `AesGcmKdw192_Casc6Seg_out_v18`, `AesGcmKdw192.Casc6Seg.out_v18_dd`, `AesGcmKdw192_Casc6Seg_out_v19`, `AesGcmKdw192.Casc6Seg.out_v19_dd`, `AesGcmKdw192.Casc6Seg.out_v1_dd`, `AesGcmKdw192_Casc6Seg_out_v20`, `AesGcmKdw192.Casc6Seg.out_v20_dd`, `AesGcmKdw192_Casc6Seg_out_v21`, `AesGcmKdw192.Casc6Seg.out_v21_dd`, `AesGcmKdw192_Casc6Seg_out_v22`, `AesGcmKdw192.Casc6Seg.out_v22_dd`, `AesGcmKdw192_Casc6Seg_out_v23`, `AesGcmKdw192.Casc6Seg.out_v23_dd`, `AesGcmKdw192_Casc6Seg_out_v24`, `AesGcmKdw192.Casc6Seg.out_v24_dd`, `AesGcmKdw192_Casc6Seg_out_v25`, `AesGcmKdw192.Casc6Seg.out_v25_dd`, `AesGcmKdw192_Casc6Seg_out_v29`, `AesGcmKdw192.Casc6Seg.out_v29_dd`, `AesGcmKdw192_Casc6Seg_out_v30`, `AesGcmKdw192.Casc6Seg.out_v30_dd`, `AesGcmKdw192_Casc6Seg_out_v31`, `AesGcmKdw192.Casc6Seg.out_v31_dd`, `AesGcmKdw192_Casc6Seg_out_v7`, `AesGcmKdw192.Casc6Seg.out_v7_dd`, `AesGcmKdw192_Casc6Seg_out_v9`, `AesGcmKdw192.Casc6Seg.out_v9_dd`, `AesGcmKdw192_HeadSeg_out_flags`, `AesGcmKdw192.HeadSeg.out_flags_dd`, `AesGcmKdw192_HeadSeg_out_x10`, `AesGcmKdw192.HeadSeg.out_x10_dd`, `AesGcmKdw192_HeadSeg_out_x16`, `AesGcmKdw192.HeadSeg.out_x16_dd`, `AesGcmKdw192_HeadSeg_out_x3`, `AesGcmKdw192.HeadSeg.out_x3_dd`, `AesGcmKdw192_HeadSeg_out_x4`, `AesGcmKdw192.HeadSeg.out_x4_dd`, `AesGcmKdw192_HeadSeg_out_x5`, `AesGcmKdw192.HeadSeg.out_x5_dd`, `AesGcmKdw192_HeadSeg_out_x8`, `AesGcmKdw192.HeadSeg.out_x8_dd`, `AesGcmKdw192_HeadSeg_out_x9`, `AesGcmKdw192.HeadSeg.out_x9_dd`, `AesGcmKdw192_TStartSeg_agree`, `AesGcmKdw192.TStartSeg.agree_dd`, `AesGcmKdw192_TStartSeg_out_flags`, `AesGcmKdw192.TStartSeg.out_flags_dd`, `AesGcmKdw192_TStartSeg_out_mem`, `AesGcmKdw192.TStartSeg.out_mem_dd`, `AesGcmKdw192_TStartSeg_out_v1`, `AesGcmKdw192_TStartSeg_out_v12`, `AesGcmKdw192.TStartSeg.out_v12_dd`, `AesGcmKdw192_TStartSeg_out_v16`, `AesGcmKdw192.TStartSeg.out_v16_dd`, `AesGcmKdw192.TStartSeg.out_v1_dd`, `AesGcmKdw192_TStartSeg_out_v2`, `AesGcmKdw192_TStartSeg_out_v20`, `AesGcmKdw192.TStartSeg.out_v20_dd`, `AesGcmKdw192_TStartSeg_out_v21`, `AesGcmKdw192.TStartSeg.out_v21_dd`, `AesGcmKdw192_TStartSeg_out_v22`, `AesGcmKdw192.TStartSeg.out_v22_dd`, `AesGcmKdw192_TStartSeg_out_v23`, `AesGcmKdw192.TStartSeg.out_v23_dd`, `AesGcmKdw192_TStartSeg_out_v24`, `AesGcmKdw192.TStartSeg.out_v24_dd`, `AesGcmKdw192_TStartSeg_out_v25`, `AesGcmKdw192.TStartSeg.out_v25_dd`, `AesGcmKdw192_TStartSeg_out_v29`, `AesGcmKdw192.TStartSeg.out_v29_dd`, `AesGcmKdw192.TStartSeg.out_v2_dd`, `AesGcmKdw192_TStartSeg_out_v3`, `AesGcmKdw192_TStartSeg_out_v30`, `AesGcmKdw192.TStartSeg.out_v30_dd`, `AesGcmKdw192_TStartSeg_out_v31`, `AesGcmKdw192.TStartSeg.out_v31_dd`, `AesGcmKdw192.TStartSeg.out_v3_dd`, `AesGcmKdw192_TStartSeg_out_v4`, `AesGcmKdw192.TStartSeg.out_v4_dd`, `AesGcmKdw192_TStartSeg_out_v5`, `AesGcmKdw192.TStartSeg.out_v5_dd`, `AesGcmKdw192_TStartSeg_out_v6`, `AesGcmKdw192.TStartSeg.out_v6_dd`, `AesGcmKdw192_TStartSeg_out_v7`, `AesGcmKdw192.TStartSeg.out_v7_dd`, `AesGcmKdw192_TStartSeg_out_v9`, `AesGcmKdw192.TStartSeg.out_v9_dd`, `AesGcmKdw192_TStartSeg_out_x0`, `AesGcmKdw192.TStartSeg.out_x0_dd`, `AesGcmKdw192_TStartSeg_out_x5`, `AesGcmKdw192.TStartSeg.out_x5_dd`, `AesGcmKdw192_aes12_gctr`, `AesGcmKdw192.aes12_gctr_dd`, `AesGcmKdw192_after_loop`, `AesGcmKdw192.after_loop_dd`, `AesGcmKdw192_at_of_load`, `AesGcmKdw192.at_of_load_dd`, `AesGcmKdw192_br_da4`, `AesGcmKdw192.br_da4_dd`, `AesGcmKdw192_casc1_step`, `AesGcmKdw192.casc1_step_dd`, `AesGcmKdw192_casc2_step`, `AesGcmKdw192.casc2_step_dd`, `AesGcmKdw192_casc3_step`, `AesGcmKdw192.casc3_step_dd`, `AesGcmKdw192_casc4_step`, `AesGcmKdw192.casc4_step_dd`, `AesGcmKdw192_casc5_step`, `AesGcmKdw192.casc5_step_dd`, `AesGcmKdw192_casc6_step`, `AesGcmKdw192.casc6_step_dd`, `AesGcmKdw192_chainBody`, `AesGcmKdw192.chainBody_dd`, `AesGcmKdw192_chainTail`, `AesGcmKdw192.chainTail_dd`, `AesGcmKdw192_ctrBlk_bytes`, `AesGcmKdw192.ctrBlk_bytes_dd`, `AesGcmKdw192_ext8_self`, `AesGcmKdw192.ext8_self_dd`, `AesGcmKdw192_fin_step`, `AesGcmKdw192.fin_step_dd`, `AesGcmKdw192_front_run`, `AesGcmKdw192.front_run_dd`, `AesGcmKdw192_goTStart`, `AesGcmKdw192.goTStart_dd`, `AesGcmKdw192_head_aes`, `AesGcmKdw192.head_aes_dd`, `AesGcmKdw192_head_misc`, `AesGcmKdw192.head_misc_dd`, `AesGcmKdw192_in_block`, `AesGcmKdw192.in_block_dd`, `AesGcmKdw192_ks_of_tail`, `AesGcmKdw192.ks_of_tail_dd`, `AesGcmKdw192_loop_to_tail`, `AesGcmKdw192.loop_to_tail_dd`, `AesGcmKdw192_out_of_ks`, `AesGcmKdw192.out_of_ks_dd`, `AesGcmKdw192_reachHead`, `AesGcmKdw192.reachHead_dd`, `AesGcmKdw192_run_mid`, `AesGcmKdw192.run_mid_dd`, `AesGcmKdw192_seg_ghash`, `AesGcmKdw192.seg_ghash_dd`, `AesGcmKdw192_stage1_step`, `AesGcmKdw192.stage1_step_dd`, `AesGcmKdw192_stage2_step`, `AesGcmKdw192.stage2_step_dd`, `AesGcmKdw192_stage3_step`, `AesGcmKdw192.stage3_step_dd`, `AesGcmKdw192_stage4_step`, `AesGcmKdw192.stage4_step_dd`, `AesGcmKdw192_stage5_step`, `AesGcmKdw192.stage5_step_dd`, `AesGcmKdw192_stage6_step`, `AesGcmKdw192.stage6_step_dd`, `AesGcmKdw192_stage7_step`, `AesGcmKdw192.stage7_step_dd`, `AesGcmKdw192_tab_read`, `AesGcmKdw192.tab_read_dd`, `AesGcmKdw192_tstart_step`, `AesGcmKdw192.tstart_step_dd`, `AesGcmKdw256_Casc1Seg_agree`, `AesGcmKdw256.Casc1Seg.agree_dd`, `AesGcmKdw256_Casc1Seg_out_flags`, `AesGcmKdw256.Casc1Seg.out_flags_dd`, `AesGcmKdw256_Casc1Seg_out_mem`, `AesGcmKdw256.Casc1Seg.out_mem_dd`, `AesGcmKdw256_Casc1Seg_out_v1`, `AesGcmKdw256_Casc1Seg_out_v12`, `AesGcmKdw256.Casc1Seg.out_v12_dd`, `AesGcmKdw256_Casc1Seg_out_v16`, `AesGcmKdw256.Casc1Seg.out_v16_dd`, `AesGcmKdw256_Casc1Seg_out_v17`, `AesGcmKdw256.Casc1Seg.out_v17_dd`, `AesGcmKdw256_Casc1Seg_out_v18`, `AesGcmKdw256.Casc1Seg.out_v18_dd`, `AesGcmKdw256_Casc1Seg_out_v19`, `AesGcmKdw256.Casc1Seg.out_v19_dd`, `AesGcmKdw256.Casc1Seg.out_v1_dd`, `AesGcmKdw256_Casc1Seg_out_v2`, `AesGcmKdw256_Casc1Seg_out_v20`, `AesGcmKdw256.Casc1Seg.out_v20_dd`, `AesGcmKdw256_Casc1Seg_out_v21`, `AesGcmKdw256.Casc1Seg.out_v21_dd`, `AesGcmKdw256_Casc1Seg_out_v22`, `AesGcmKdw256.Casc1Seg.out_v22_dd`, `AesGcmKdw256_Casc1Seg_out_v23`, `AesGcmKdw256.Casc1Seg.out_v23_dd`, `AesGcmKdw256_Casc1Seg_out_v24`, `AesGcmKdw256.Casc1Seg.out_v24_dd`, `AesGcmKdw256_Casc1Seg_out_v25`, `AesGcmKdw256.Casc1Seg.out_v25_dd`, `AesGcmKdw256_Casc1Seg_out_v29`, `AesGcmKdw256.Casc1Seg.out_v29_dd`, `AesGcmKdw256.Casc1Seg.out_v2_dd`, `AesGcmKdw256_Casc1Seg_out_v3`, `AesGcmKdw256_Casc1Seg_out_v30`, `AesGcmKdw256.Casc1Seg.out_v30_dd`, `AesGcmKdw256_Casc1Seg_out_v31`, `AesGcmKdw256.Casc1Seg.out_v31_dd`, `AesGcmKdw256.Casc1Seg.out_v3_dd`, `AesGcmKdw256_Casc1Seg_out_v4`, `AesGcmKdw256.Casc1Seg.out_v4_dd`, `AesGcmKdw256_Casc1Seg_out_v5`, `AesGcmKdw256.Casc1Seg.out_v5_dd`, `AesGcmKdw256_Casc1Seg_out_v6`, `AesGcmKdw256.Casc1Seg.out_v6_dd`, `AesGcmKdw256_Casc1Seg_out_v7`, `AesGcmKdw256.Casc1Seg.out_v7_dd`, `AesGcmKdw256_Casc1Seg_out_v9`, `AesGcmKdw256.Casc1Seg.out_v9_dd`, `AesGcmKdw256_Casc2Seg_agree`, `AesGcmKdw256.Casc2Seg.agree_dd`, `AesGcmKdw256_Casc2Seg_out_flags`, `AesGcmKdw256.Casc2Seg.out_flags_dd`, `AesGcmKdw256_Casc2Seg_out_mem`, `AesGcmKdw256.Casc2Seg.out_mem_dd`, `AesGcmKdw256_Casc2Seg_out_v1`, `AesGcmKdw256_Casc2Seg_out_v12`, `AesGcmKdw256.Casc2Seg.out_v12_dd`, `AesGcmKdw256_Casc2Seg_out_v16`, `AesGcmKdw256.Casc2Seg.out_v16_dd`, `AesGcmKdw256_Casc2Seg_out_v17`, `AesGcmKdw256.Casc2Seg.out_v17_dd`, `AesGcmKdw256_Casc2Seg_out_v18`, `AesGcmKdw256.Casc2Seg.out_v18_dd`, `AesGcmKdw256_Casc2Seg_out_v19`, `AesGcmKdw256.Casc2Seg.out_v19_dd`, `AesGcmKdw256.Casc2Seg.out_v1_dd`, `AesGcmKdw256_Casc2Seg_out_v20`, `AesGcmKdw256.Casc2Seg.out_v20_dd`, `AesGcmKdw256_Casc2Seg_out_v21`, `AesGcmKdw256.Casc2Seg.out_v21_dd`, `AesGcmKdw256_Casc2Seg_out_v22`, `AesGcmKdw256.Casc2Seg.out_v22_dd`, `AesGcmKdw256_Casc2Seg_out_v23`, `AesGcmKdw256.Casc2Seg.out_v23_dd`, `AesGcmKdw256_Casc2Seg_out_v24`, `AesGcmKdw256.Casc2Seg.out_v24_dd`, `AesGcmKdw256_Casc2Seg_out_v25`, `AesGcmKdw256.Casc2Seg.out_v25_dd`, `AesGcmKdw256_Casc2Seg_out_v29`, `AesGcmKdw256.Casc2Seg.out_v29_dd`, `AesGcmKdw256_Casc2Seg_out_v3`, `AesGcmKdw256_Casc2Seg_out_v30`, `AesGcmKdw256.Casc2Seg.out_v30_dd`, `AesGcmKdw256_Casc2Seg_out_v31`, `AesGcmKdw256.Casc2Seg.out_v31_dd`, `AesGcmKdw256.Casc2Seg.out_v3_dd`, `AesGcmKdw256_Casc2Seg_out_v4`, `AesGcmKdw256.Casc2Seg.out_v4_dd`, `AesGcmKdw256_Casc2Seg_out_v5`, `AesGcmKdw256.Casc2Seg.out_v5_dd`, `AesGcmKdw256_Casc2Seg_out_v6`, `AesGcmKdw256.Casc2Seg.out_v6_dd`, `AesGcmKdw256_Casc2Seg_out_v7`, `AesGcmKdw256.Casc2Seg.out_v7_dd`, `AesGcmKdw256_Casc2Seg_out_v9`, `AesGcmKdw256.Casc2Seg.out_v9_dd`, `AesGcmKdw256_Casc3Seg_agree`, `AesGcmKdw256.Casc3Seg.agree_dd`, `AesGcmKdw256_Casc3Seg_out_flags`, `AesGcmKdw256.Casc3Seg.out_flags_dd`, `AesGcmKdw256_Casc3Seg_out_mem`, `AesGcmKdw256.Casc3Seg.out_mem_dd`, `AesGcmKdw256_Casc3Seg_out_v1`, `AesGcmKdw256_Casc3Seg_out_v12`, `AesGcmKdw256.Casc3Seg.out_v12_dd`, `AesGcmKdw256_Casc3Seg_out_v16`, `AesGcmKdw256.Casc3Seg.out_v16_dd`, `AesGcmKdw256_Casc3Seg_out_v17`, `AesGcmKdw256.Casc3Seg.out_v17_dd`, `AesGcmKdw256_Casc3Seg_out_v18`, `AesGcmKdw256.Casc3Seg.out_v18_dd`, `AesGcmKdw256_Casc3Seg_out_v19`, `AesGcmKdw256.Casc3Seg.out_v19_dd`, `AesGcmKdw256.Casc3Seg.out_v1_dd`, `AesGcmKdw256_Casc3Seg_out_v20`, `AesGcmKdw256.Casc3Seg.out_v20_dd`, `AesGcmKdw256_Casc3Seg_out_v21`, `AesGcmKdw256.Casc3Seg.out_v21_dd`, `AesGcmKdw256_Casc3Seg_out_v22`, `AesGcmKdw256.Casc3Seg.out_v22_dd`, `AesGcmKdw256_Casc3Seg_out_v23`, `AesGcmKdw256.Casc3Seg.out_v23_dd`, `AesGcmKdw256_Casc3Seg_out_v24`, `AesGcmKdw256.Casc3Seg.out_v24_dd`, `AesGcmKdw256_Casc3Seg_out_v25`, `AesGcmKdw256.Casc3Seg.out_v25_dd`, `AesGcmKdw256_Casc3Seg_out_v29`, `AesGcmKdw256.Casc3Seg.out_v29_dd`, `AesGcmKdw256_Casc3Seg_out_v30`, `AesGcmKdw256.Casc3Seg.out_v30_dd`, `AesGcmKdw256_Casc3Seg_out_v31`, `AesGcmKdw256.Casc3Seg.out_v31_dd`, `AesGcmKdw256_Casc3Seg_out_v4`, `AesGcmKdw256.Casc3Seg.out_v4_dd`, `AesGcmKdw256_Casc3Seg_out_v5`, `AesGcmKdw256.Casc3Seg.out_v5_dd`, `AesGcmKdw256_Casc3Seg_out_v6`, `AesGcmKdw256.Casc3Seg.out_v6_dd`, `AesGcmKdw256_Casc3Seg_out_v7`, `AesGcmKdw256.Casc3Seg.out_v7_dd`, `AesGcmKdw256_Casc3Seg_out_v9`, `AesGcmKdw256.Casc3Seg.out_v9_dd`, `AesGcmKdw256_Casc4Seg_agree`, `AesGcmKdw256.Casc4Seg.agree_dd`, `AesGcmKdw256_Casc4Seg_out_flags`, `AesGcmKdw256.Casc4Seg.out_flags_dd`, `AesGcmKdw256_Casc4Seg_out_mem`, `AesGcmKdw256.Casc4Seg.out_mem_dd`, `AesGcmKdw256_Casc4Seg_out_v1`, `AesGcmKdw256_Casc4Seg_out_v12`, `AesGcmKdw256.Casc4Seg.out_v12_dd`, `AesGcmKdw256_Casc4Seg_out_v16`, `AesGcmKdw256.Casc4Seg.out_v16_dd`, `AesGcmKdw256_Casc4Seg_out_v17`, `AesGcmKdw256.Casc4Seg.out_v17_dd`, `AesGcmKdw256_Casc4Seg_out_v18`, `AesGcmKdw256.Casc4Seg.out_v18_dd`, `AesGcmKdw256_Casc4Seg_out_v19`, `AesGcmKdw256.Casc4Seg.out_v19_dd`, `AesGcmKdw256.Casc4Seg.out_v1_dd`, `AesGcmKdw256_Casc4Seg_out_v20`, `AesGcmKdw256.Casc4Seg.out_v20_dd`, `AesGcmKdw256_Casc4Seg_out_v21`, `AesGcmKdw256.Casc4Seg.out_v21_dd`, `AesGcmKdw256_Casc4Seg_out_v22`, `AesGcmKdw256.Casc4Seg.out_v22_dd`, `AesGcmKdw256_Casc4Seg_out_v23`, `AesGcmKdw256.Casc4Seg.out_v23_dd`, `AesGcmKdw256_Casc4Seg_out_v24`, `AesGcmKdw256.Casc4Seg.out_v24_dd`, `AesGcmKdw256_Casc4Seg_out_v25`, `AesGcmKdw256.Casc4Seg.out_v25_dd`, `AesGcmKdw256_Casc4Seg_out_v29`, `AesGcmKdw256.Casc4Seg.out_v29_dd`, `AesGcmKdw256_Casc4Seg_out_v30`, `AesGcmKdw256.Casc4Seg.out_v30_dd`, `AesGcmKdw256_Casc4Seg_out_v31`, `AesGcmKdw256.Casc4Seg.out_v31_dd`, `AesGcmKdw256_Casc4Seg_out_v5`, `AesGcmKdw256.Casc4Seg.out_v5_dd`, `AesGcmKdw256_Casc4Seg_out_v6`, `AesGcmKdw256.Casc4Seg.out_v6_dd`, `AesGcmKdw256_Casc4Seg_out_v7`, `AesGcmKdw256.Casc4Seg.out_v7_dd`, `AesGcmKdw256_Casc4Seg_out_v9`, `AesGcmKdw256.Casc4Seg.out_v9_dd`, `AesGcmKdw256_Casc5Seg_agree`, `AesGcmKdw256.Casc5Seg.agree_dd`, `AesGcmKdw256_Casc5Seg_out_flags`, `AesGcmKdw256.Casc5Seg.out_flags_dd`, `AesGcmKdw256_Casc5Seg_out_mem`, `AesGcmKdw256.Casc5Seg.out_mem_dd`, `AesGcmKdw256_Casc5Seg_out_v1`, `AesGcmKdw256_Casc5Seg_out_v12`, `AesGcmKdw256.Casc5Seg.out_v12_dd`, `AesGcmKdw256_Casc5Seg_out_v16`, `AesGcmKdw256.Casc5Seg.out_v16_dd`, `AesGcmKdw256_Casc5Seg_out_v17`, `AesGcmKdw256.Casc5Seg.out_v17_dd`, `AesGcmKdw256_Casc5Seg_out_v18`, `AesGcmKdw256.Casc5Seg.out_v18_dd`, `AesGcmKdw256_Casc5Seg_out_v19`, `AesGcmKdw256.Casc5Seg.out_v19_dd`, `AesGcmKdw256.Casc5Seg.out_v1_dd`, `AesGcmKdw256_Casc5Seg_out_v20`, `AesGcmKdw256.Casc5Seg.out_v20_dd`, `AesGcmKdw256_Casc5Seg_out_v21`, `AesGcmKdw256.Casc5Seg.out_v21_dd`, `AesGcmKdw256_Casc5Seg_out_v22`, `AesGcmKdw256.Casc5Seg.out_v22_dd`, `AesGcmKdw256_Casc5Seg_out_v23`, `AesGcmKdw256.Casc5Seg.out_v23_dd`, `AesGcmKdw256_Casc5Seg_out_v24`, `AesGcmKdw256.Casc5Seg.out_v24_dd`, `AesGcmKdw256_Casc5Seg_out_v25`, `AesGcmKdw256.Casc5Seg.out_v25_dd`, `AesGcmKdw256_Casc5Seg_out_v29`, `AesGcmKdw256.Casc5Seg.out_v29_dd`, `AesGcmKdw256_Casc5Seg_out_v30`, `AesGcmKdw256.Casc5Seg.out_v30_dd`, `AesGcmKdw256_Casc5Seg_out_v31`, `AesGcmKdw256.Casc5Seg.out_v31_dd`, `AesGcmKdw256_Casc5Seg_out_v6`, `AesGcmKdw256.Casc5Seg.out_v6_dd`, `AesGcmKdw256_Casc5Seg_out_v7`, `AesGcmKdw256.Casc5Seg.out_v7_dd`, `AesGcmKdw256_Casc5Seg_out_v9`, `AesGcmKdw256.Casc5Seg.out_v9_dd`, `AesGcmKdw256_Casc6Seg_agree`, `AesGcmKdw256.Casc6Seg.agree_dd`, `AesGcmKdw256_Casc6Seg_out_flags`, `AesGcmKdw256.Casc6Seg.out_flags_dd`, `AesGcmKdw256_Casc6Seg_out_mem`, `AesGcmKdw256.Casc6Seg.out_mem_dd`, `AesGcmKdw256_Casc6Seg_out_v1`, `AesGcmKdw256_Casc6Seg_out_v12`, `AesGcmKdw256.Casc6Seg.out_v12_dd`, `AesGcmKdw256_Casc6Seg_out_v16`, `AesGcmKdw256.Casc6Seg.out_v16_dd`, `AesGcmKdw256_Casc6Seg_out_v17`, `AesGcmKdw256.Casc6Seg.out_v17_dd`, `AesGcmKdw256_Casc6Seg_out_v18`, `AesGcmKdw256.Casc6Seg.out_v18_dd`, `AesGcmKdw256_Casc6Seg_out_v19`, `AesGcmKdw256.Casc6Seg.out_v19_dd`, `AesGcmKdw256.Casc6Seg.out_v1_dd`, `AesGcmKdw256_Casc6Seg_out_v20`, `AesGcmKdw256.Casc6Seg.out_v20_dd`, `AesGcmKdw256_Casc6Seg_out_v21`, `AesGcmKdw256.Casc6Seg.out_v21_dd`, `AesGcmKdw256_Casc6Seg_out_v22`, `AesGcmKdw256.Casc6Seg.out_v22_dd`, `AesGcmKdw256_Casc6Seg_out_v23`, `AesGcmKdw256.Casc6Seg.out_v23_dd`, `AesGcmKdw256_Casc6Seg_out_v24`, `AesGcmKdw256.Casc6Seg.out_v24_dd`, `AesGcmKdw256_Casc6Seg_out_v25`, `AesGcmKdw256.Casc6Seg.out_v25_dd`, `AesGcmKdw256_Casc6Seg_out_v29`, `AesGcmKdw256.Casc6Seg.out_v29_dd`, `AesGcmKdw256_Casc6Seg_out_v30`, `AesGcmKdw256.Casc6Seg.out_v30_dd`, `AesGcmKdw256_Casc6Seg_out_v31`, `AesGcmKdw256.Casc6Seg.out_v31_dd`, `AesGcmKdw256_Casc6Seg_out_v7`, `AesGcmKdw256.Casc6Seg.out_v7_dd`, `AesGcmKdw256_Casc6Seg_out_v9`, `AesGcmKdw256.Casc6Seg.out_v9_dd`, `AesGcmKdw256_HeadSeg_out_flags`, `AesGcmKdw256.HeadSeg.out_flags_dd`, `AesGcmKdw256_HeadSeg_out_x0`, `AesGcmKdw256.HeadSeg.out_x0_dd`, `AesGcmKdw256_HeadSeg_out_x1`, `AesGcmKdw256_HeadSeg_out_x10`, `AesGcmKdw256.HeadSeg.out_x10_dd`, `AesGcmKdw256_HeadSeg_out_x16`, `AesGcmKdw256.HeadSeg.out_x16_dd`, `AesGcmKdw256.HeadSeg.out_x1_dd`, `AesGcmKdw256_HeadSeg_out_x2`, `AesGcmKdw256.HeadSeg.out_x2_dd`, `AesGcmKdw256_HeadSeg_out_x3`, `AesGcmKdw256.HeadSeg.out_x3_dd`, `AesGcmKdw256_HeadSeg_out_x4`, `AesGcmKdw256.HeadSeg.out_x4_dd`, `AesGcmKdw256_HeadSeg_out_x5`, `AesGcmKdw256.HeadSeg.out_x5_dd`, `AesGcmKdw256_HeadSeg_out_x8`, `AesGcmKdw256.HeadSeg.out_x8_dd`, `AesGcmKdw256_HeadSeg_out_x9`, `AesGcmKdw256.HeadSeg.out_x9_dd`, `AesGcmKdw256_TStartSeg_agree`, `AesGcmKdw256.TStartSeg.agree_dd`, `AesGcmKdw256_TStartSeg_out_flags`, `AesGcmKdw256.TStartSeg.out_flags_dd`, `AesGcmKdw256_TStartSeg_out_mem`, `AesGcmKdw256.TStartSeg.out_mem_dd`, `AesGcmKdw256_TStartSeg_out_v1`, `AesGcmKdw256_TStartSeg_out_v12`, `AesGcmKdw256.TStartSeg.out_v12_dd`, `AesGcmKdw256_TStartSeg_out_v16`, `AesGcmKdw256.TStartSeg.out_v16_dd`, `AesGcmKdw256.TStartSeg.out_v1_dd`, `AesGcmKdw256_TStartSeg_out_v2`, `AesGcmKdw256_TStartSeg_out_v20`, `AesGcmKdw256.TStartSeg.out_v20_dd`, `AesGcmKdw256_TStartSeg_out_v21`, `AesGcmKdw256.TStartSeg.out_v21_dd`, `AesGcmKdw256_TStartSeg_out_v22`, `AesGcmKdw256.TStartSeg.out_v22_dd`, `AesGcmKdw256_TStartSeg_out_v23`, `AesGcmKdw256.TStartSeg.out_v23_dd`, `AesGcmKdw256_TStartSeg_out_v24`, `AesGcmKdw256.TStartSeg.out_v24_dd`, `AesGcmKdw256_TStartSeg_out_v25`, `AesGcmKdw256.TStartSeg.out_v25_dd`, `AesGcmKdw256_TStartSeg_out_v29`, `AesGcmKdw256.TStartSeg.out_v29_dd`, `AesGcmKdw256.TStartSeg.out_v2_dd`, `AesGcmKdw256_TStartSeg_out_v3`, `AesGcmKdw256_TStartSeg_out_v30`, `AesGcmKdw256.TStartSeg.out_v30_dd`, `AesGcmKdw256_TStartSeg_out_v31`, `AesGcmKdw256.TStartSeg.out_v31_dd`, `AesGcmKdw256.TStartSeg.out_v3_dd`, `AesGcmKdw256_TStartSeg_out_v4`, `AesGcmKdw256.TStartSeg.out_v4_dd`, `AesGcmKdw256_TStartSeg_out_v5`, `AesGcmKdw256.TStartSeg.out_v5_dd`, `AesGcmKdw256_TStartSeg_out_v6`, `AesGcmKdw256.TStartSeg.out_v6_dd`, `AesGcmKdw256_TStartSeg_out_v7`, `AesGcmKdw256.TStartSeg.out_v7_dd`, `AesGcmKdw256_TStartSeg_out_v9`, `AesGcmKdw256.TStartSeg.out_v9_dd`, `AesGcmKdw256_TStartSeg_out_x0`, `AesGcmKdw256.TStartSeg.out_x0_dd`, `AesGcmKdw256_TStartSeg_out_x5`, `AesGcmKdw256.TStartSeg.out_x5_dd`, `AesGcmKdw256_aes10_gctr`, `AesGcmKdw256.aes10_gctr_dd`, `AesGcmKdw256_after_loop`, `AesGcmKdw256.after_loop_dd`, `AesGcmKdw256_at_of_load`, `AesGcmKdw256.at_of_load_dd`, `AesGcmKdw256_br_f2c`, `AesGcmKdw256.br_f2c_dd`, `AesGcmKdw256_br_f5c`, `AesGcmKdw256.br_f5c_dd`, `AesGcmKdw256_br_f7c`, `AesGcmKdw256.br_f7c_dd`, `AesGcmKdw256_br_f98`, `AesGcmKdw256.br_f98_dd`, `AesGcmKdw256_br_fb0`, `AesGcmKdw256.br_fb0_dd`, `AesGcmKdw256_br_fc8`, `AesGcmKdw256.br_fc8_dd`, `AesGcmKdw256_br_fd8`, `AesGcmKdw256.br_fd8_dd`, `AesGcmKdw256_casc1_step`, `AesGcmKdw256.casc1_step_dd`, `AesGcmKdw256_casc2_step`, `AesGcmKdw256.casc2_step_dd`, `AesGcmKdw256_casc3_step`, `AesGcmKdw256.casc3_step_dd`, `AesGcmKdw256_casc4_step`, `AesGcmKdw256.casc4_step_dd`, `AesGcmKdw256_casc5_step`, `AesGcmKdw256.casc5_step_dd`, `AesGcmKdw256_casc6_step`, `AesGcmKdw256.casc6_step_dd`, `AesGcmKdw256_casc7_step`, `AesGcmKdw256.casc7_step_dd`, `AesGcmKdw256_casc_cond`, `AesGcmKdw256.casc_cond_dd`, `AesGcmKdw256_casc_to_c`, `AesGcmKdw256.casc_to_c_dd`, `AesGcmKdw256_casc_to_s`, `AesGcmKdw256.casc_to_s_dd`, `AesGcmKdw256_chainBody`, `AesGcmKdw256.chainBody_dd`, `AesGcmKdw256_chainTail`, `AesGcmKdw256.chainTail_dd`, `AesGcmKdw256_ctrBlk_bytes`, `AesGcmKdw256.ctrBlk_bytes_dd`, `AesGcmKdw256_ext8_self`, `AesGcmKdw256.ext8_self_dd`, `AesGcmKdw256_fin_step`, `AesGcmKdw256.fin_step_dd`, `AesGcmKdw256_front_run`, `AesGcmKdw256.front_run_dd`, `AesGcmKdw256_goCasc1`, `AesGcmKdw256.goCasc1_dd`, `AesGcmKdw256_goCasc2`, `AesGcmKdw256.goCasc2_dd`, `AesGcmKdw256_goCasc3`, `AesGcmKdw256.goCasc3_dd`, `AesGcmKdw256_goCasc4`, `AesGcmKdw256.goCasc4_dd`, `AesGcmKdw256_goCasc5`, `AesGcmKdw256.goCasc5_dd`, `AesGcmKdw256_goCasc6`, `AesGcmKdw256.goCasc6_dd`, `AesGcmKdw256_goTStart`, `AesGcmKdw256.goTStart_dd`, `AesGcmKdw256_head_aes`, `AesGcmKdw256.head_aes_dd`, `AesGcmKdw256_head_misc`, `AesGcmKdw256.head_misc_dd`, `AesGcmKdw256_head_x`, `AesGcmKdw256.head_x_dd`, `AesGcmKdw256_in_block`, `AesGcmKdw256.in_block_dd`, `AesGcmKdw256_ks_of_tail`, `AesGcmKdw256.ks_of_tail_dd`, `AesGcmKdw256_load_ptrs`, `AesGcmKdw256.load_ptrs_dd`, `AesGcmKdw256_main_nonempty`, `AesGcmKdw256.main_nonempty_dd`, `AesGcmKdw256_out_of_ks`, `AesGcmKdw256.out_of_ks_dd`, `AesGcmKdw256_reachHead`, `AesGcmKdw256.reachHead_dd`, `AesGcmKdw256_rev64_ext8`, `AesGcmKdw256.rev64_ext8_dd`, `AesGcmKdw256_run_mid`, `AesGcmKdw256.run_mid_dd`, `AesGcmKdw256_seg_ghash`, `AesGcmKdw256.seg_ghash_dd`, `AesGcmKdw256_tab_read`, `AesGcmKdw256.tab_read_dd`, `AesGcmKdw256_tail_run_nl`, `AesGcmKdw256.tail_run_nl_dd`, `AesGcmKdw256_tstart_step`, `AesGcmKdw256.tstart_step_dd`, `AesGcmKdw_Casc1Seg_agree`, `AesGcmKdw.Casc1Seg.agree_dd`, `AesGcmKdw_Casc1Seg_out_flags`, `AesGcmKdw.Casc1Seg.out_flags_dd`, `AesGcmKdw_Casc1Seg_out_mem`, `AesGcmKdw.Casc1Seg.out_mem_dd`, `AesGcmKdw_Casc1Seg_out_v1`, `AesGcmKdw_Casc1Seg_out_v12`, `AesGcmKdw.Casc1Seg.out_v12_dd`, `AesGcmKdw_Casc1Seg_out_v16`, `AesGcmKdw.Casc1Seg.out_v16_dd`, `AesGcmKdw_Casc1Seg_out_v17`, `AesGcmKdw.Casc1Seg.out_v17_dd`, `AesGcmKdw_Casc1Seg_out_v18`, `AesGcmKdw.Casc1Seg.out_v18_dd`, `AesGcmKdw_Casc1Seg_out_v19`, `AesGcmKdw.Casc1Seg.out_v19_dd`, `AesGcmKdw.Casc1Seg.out_v1_dd`, `AesGcmKdw_Casc1Seg_out_v2`, `AesGcmKdw_Casc1Seg_out_v20`, `AesGcmKdw.Casc1Seg.out_v20_dd`, `AesGcmKdw_Casc1Seg_out_v21`, `AesGcmKdw.Casc1Seg.out_v21_dd`, `AesGcmKdw_Casc1Seg_out_v22`, `AesGcmKdw.Casc1Seg.out_v22_dd`, `AesGcmKdw_Casc1Seg_out_v23`, `AesGcmKdw.Casc1Seg.out_v23_dd`, `AesGcmKdw_Casc1Seg_out_v24`, `AesGcmKdw.Casc1Seg.out_v24_dd`, `AesGcmKdw_Casc1Seg_out_v25`, `AesGcmKdw.Casc1Seg.out_v25_dd`, `AesGcmKdw_Casc1Seg_out_v29`, `AesGcmKdw.Casc1Seg.out_v29_dd`, `AesGcmKdw.Casc1Seg.out_v2_dd`, `AesGcmKdw_Casc1Seg_out_v3`, `AesGcmKdw_Casc1Seg_out_v30`, `AesGcmKdw.Casc1Seg.out_v30_dd`, `AesGcmKdw_Casc1Seg_out_v31`, `AesGcmKdw.Casc1Seg.out_v31_dd`, `AesGcmKdw.Casc1Seg.out_v3_dd`, `AesGcmKdw_Casc1Seg_out_v4`, `AesGcmKdw.Casc1Seg.out_v4_dd`, `AesGcmKdw_Casc1Seg_out_v5`, `AesGcmKdw.Casc1Seg.out_v5_dd`, `AesGcmKdw_Casc1Seg_out_v6`, `AesGcmKdw.Casc1Seg.out_v6_dd`, `AesGcmKdw_Casc1Seg_out_v7`, `AesGcmKdw.Casc1Seg.out_v7_dd`, `AesGcmKdw_Casc1Seg_out_v9`, `AesGcmKdw.Casc1Seg.out_v9_dd`, `AesGcmKdw_Casc2Seg_agree`, `AesGcmKdw.Casc2Seg.agree_dd`, `AesGcmKdw_Casc2Seg_out_flags`, `AesGcmKdw.Casc2Seg.out_flags_dd`, `AesGcmKdw_Casc2Seg_out_mem`, `AesGcmKdw.Casc2Seg.out_mem_dd`, `AesGcmKdw_Casc2Seg_out_v1`, `AesGcmKdw_Casc2Seg_out_v12`, `AesGcmKdw.Casc2Seg.out_v12_dd`, `AesGcmKdw_Casc2Seg_out_v16`, `AesGcmKdw.Casc2Seg.out_v16_dd`, `AesGcmKdw_Casc2Seg_out_v17`, `AesGcmKdw.Casc2Seg.out_v17_dd`, `AesGcmKdw_Casc2Seg_out_v18`, `AesGcmKdw.Casc2Seg.out_v18_dd`, `AesGcmKdw_Casc2Seg_out_v19`, `AesGcmKdw.Casc2Seg.out_v19_dd`, `AesGcmKdw.Casc2Seg.out_v1_dd`, `AesGcmKdw_Casc2Seg_out_v20`, `AesGcmKdw.Casc2Seg.out_v20_dd`, `AesGcmKdw_Casc2Seg_out_v21`, `AesGcmKdw.Casc2Seg.out_v21_dd`, `AesGcmKdw_Casc2Seg_out_v22`, `AesGcmKdw.Casc2Seg.out_v22_dd`, `AesGcmKdw_Casc2Seg_out_v23`, `AesGcmKdw.Casc2Seg.out_v23_dd`, `AesGcmKdw_Casc2Seg_out_v24`, `AesGcmKdw.Casc2Seg.out_v24_dd`, `AesGcmKdw_Casc2Seg_out_v25`, `AesGcmKdw.Casc2Seg.out_v25_dd`, `AesGcmKdw_Casc2Seg_out_v29`, `AesGcmKdw.Casc2Seg.out_v29_dd`, `AesGcmKdw_Casc2Seg_out_v3`, `AesGcmKdw_Casc2Seg_out_v30`, `AesGcmKdw.Casc2Seg.out_v30_dd`, `AesGcmKdw_Casc2Seg_out_v31`, `AesGcmKdw.Casc2Seg.out_v31_dd`, `AesGcmKdw.Casc2Seg.out_v3_dd`, `AesGcmKdw_Casc2Seg_out_v4`, `AesGcmKdw.Casc2Seg.out_v4_dd`, `AesGcmKdw_Casc2Seg_out_v5`, `AesGcmKdw.Casc2Seg.out_v5_dd`, `AesGcmKdw_Casc2Seg_out_v6`, `AesGcmKdw.Casc2Seg.out_v6_dd`, `AesGcmKdw_Casc2Seg_out_v7`, `AesGcmKdw.Casc2Seg.out_v7_dd`, `AesGcmKdw_Casc2Seg_out_v9`, `AesGcmKdw.Casc2Seg.out_v9_dd`, `AesGcmKdw_Casc3Seg_agree`, `AesGcmKdw.Casc3Seg.agree_dd`, `AesGcmKdw_Casc3Seg_out_flags`, `AesGcmKdw.Casc3Seg.out_flags_dd`, `AesGcmKdw_Casc3Seg_out_mem`, `AesGcmKdw.Casc3Seg.out_mem_dd`, `AesGcmKdw_Casc3Seg_out_v1`, `AesGcmKdw_Casc3Seg_out_v12`, `AesGcmKdw.Casc3Seg.out_v12_dd`, `AesGcmKdw_Casc3Seg_out_v16`, `AesGcmKdw.Casc3Seg.out_v16_dd`, `AesGcmKdw_Casc3Seg_out_v17`, `AesGcmKdw.Casc3Seg.out_v17_dd`, `AesGcmKdw_Casc3Seg_out_v18`, `AesGcmKdw.Casc3Seg.out_v18_dd`, `AesGcmKdw_Casc3Seg_out_v19`, `AesGcmKdw.Casc3Seg.out_v19_dd`, `AesGcmKdw.Casc3Seg.out_v1_dd`, `AesGcmKdw_Casc3Seg_out_v20`, `AesGcmKdw.Casc3Seg.out_v20_dd`, `AesGcmKdw_Casc3Seg_out_v21`, `AesGcmKdw.Casc3Seg.out_v21_dd`, `AesGcmKdw_Casc3Seg_out_v22`, `AesGcmKdw.Casc3Seg.out_v22_dd`, `AesGcmKdw_Casc3Seg_out_v23`, `AesGcmKdw.Casc3Seg.out_v23_dd`, `AesGcmKdw_Casc3Seg_out_v24`, `AesGcmKdw.Casc3Seg.out_v24_dd`, `AesGcmKdw_Casc3Seg_out_v25`, `AesGcmKdw.Casc3Seg.out_v25_dd`, `AesGcmKdw_Casc3Seg_out_v29`, `AesGcmKdw.Casc3Seg.out_v29_dd`, `AesGcmKdw_Casc3Seg_out_v30`, `AesGcmKdw.Casc3Seg.out_v30_dd`, `AesGcmKdw_Casc3Seg_out_v31`, `AesGcmKdw.Casc3Seg.out_v31_dd`, `AesGcmKdw_Casc3Seg_out_v4`, `AesGcmKdw.Casc3Seg.out_v4_dd`, `AesGcmKdw_Casc3Seg_out_v5`, `AesGcmKdw.Casc3Seg.out_v5_dd`, `AesGcmKdw_Casc3Seg_out_v6`, `AesGcmKdw.Casc3Seg.out_v6_dd`, `AesGcmKdw_Casc3Seg_out_v7`, `AesGcmKdw.Casc3Seg.out_v7_dd`, `AesGcmKdw_Casc3Seg_out_v9`, `AesGcmKdw.Casc3Seg.out_v9_dd`, `AesGcmKdw_Casc4Seg_agree`, `AesGcmKdw.Casc4Seg.agree_dd`, `AesGcmKdw_Casc4Seg_out_flags`, `AesGcmKdw.Casc4Seg.out_flags_dd`, `AesGcmKdw_Casc4Seg_out_mem`, `AesGcmKdw.Casc4Seg.out_mem_dd`, `AesGcmKdw_Casc4Seg_out_v1`, `AesGcmKdw_Casc4Seg_out_v12`, `AesGcmKdw.Casc4Seg.out_v12_dd`, `AesGcmKdw_Casc4Seg_out_v16`, `AesGcmKdw.Casc4Seg.out_v16_dd`, `AesGcmKdw_Casc4Seg_out_v17`, `AesGcmKdw.Casc4Seg.out_v17_dd`, `AesGcmKdw_Casc4Seg_out_v18`, `AesGcmKdw.Casc4Seg.out_v18_dd`, `AesGcmKdw_Casc4Seg_out_v19`, `AesGcmKdw.Casc4Seg.out_v19_dd`, `AesGcmKdw.Casc4Seg.out_v1_dd`, `AesGcmKdw_Casc4Seg_out_v20`, `AesGcmKdw.Casc4Seg.out_v20_dd`, `AesGcmKdw_Casc4Seg_out_v21`, `AesGcmKdw.Casc4Seg.out_v21_dd`, `AesGcmKdw_Casc4Seg_out_v22`, `AesGcmKdw.Casc4Seg.out_v22_dd`, `AesGcmKdw_Casc4Seg_out_v23`, `AesGcmKdw.Casc4Seg.out_v23_dd`, `AesGcmKdw_Casc4Seg_out_v24`, `AesGcmKdw.Casc4Seg.out_v24_dd`, `AesGcmKdw_Casc4Seg_out_v25`, `AesGcmKdw.Casc4Seg.out_v25_dd`, `AesGcmKdw_Casc4Seg_out_v29`, `AesGcmKdw.Casc4Seg.out_v29_dd`, `AesGcmKdw_Casc4Seg_out_v30`, `AesGcmKdw.Casc4Seg.out_v30_dd`, `AesGcmKdw_Casc4Seg_out_v31`, `AesGcmKdw.Casc4Seg.out_v31_dd`, `AesGcmKdw_Casc4Seg_out_v5`, `AesGcmKdw.Casc4Seg.out_v5_dd`, `AesGcmKdw_Casc4Seg_out_v6`, `AesGcmKdw.Casc4Seg.out_v6_dd`, `AesGcmKdw_Casc4Seg_out_v7`, `AesGcmKdw.Casc4Seg.out_v7_dd`, `AesGcmKdw_Casc4Seg_out_v9`, `AesGcmKdw.Casc4Seg.out_v9_dd`, `AesGcmKdw_Casc5Seg_agree`, `AesGcmKdw.Casc5Seg.agree_dd`, `AesGcmKdw_Casc5Seg_out_flags`, `AesGcmKdw.Casc5Seg.out_flags_dd`, `AesGcmKdw_Casc5Seg_out_mem`, `AesGcmKdw.Casc5Seg.out_mem_dd`, `AesGcmKdw_Casc5Seg_out_v1`, `AesGcmKdw_Casc5Seg_out_v12`, `AesGcmKdw.Casc5Seg.out_v12_dd`, `AesGcmKdw_Casc5Seg_out_v16`, `AesGcmKdw.Casc5Seg.out_v16_dd`, `AesGcmKdw_Casc5Seg_out_v17`, `AesGcmKdw.Casc5Seg.out_v17_dd`, `AesGcmKdw_Casc5Seg_out_v18`, `AesGcmKdw.Casc5Seg.out_v18_dd`, `AesGcmKdw_Casc5Seg_out_v19`, `AesGcmKdw.Casc5Seg.out_v19_dd`, `AesGcmKdw.Casc5Seg.out_v1_dd`, `AesGcmKdw_Casc5Seg_out_v20`, `AesGcmKdw.Casc5Seg.out_v20_dd`, `AesGcmKdw_Casc5Seg_out_v21`, `AesGcmKdw.Casc5Seg.out_v21_dd`, `AesGcmKdw_Casc5Seg_out_v22`, `AesGcmKdw.Casc5Seg.out_v22_dd`, `AesGcmKdw_Casc5Seg_out_v23`, `AesGcmKdw.Casc5Seg.out_v23_dd`, `AesGcmKdw_Casc5Seg_out_v24`, `AesGcmKdw.Casc5Seg.out_v24_dd`, `AesGcmKdw_Casc5Seg_out_v25`, `AesGcmKdw.Casc5Seg.out_v25_dd`, `AesGcmKdw_Casc5Seg_out_v29`, `AesGcmKdw.Casc5Seg.out_v29_dd`, `AesGcmKdw_Casc5Seg_out_v30`, `AesGcmKdw.Casc5Seg.out_v30_dd`, `AesGcmKdw_Casc5Seg_out_v31`, `AesGcmKdw.Casc5Seg.out_v31_dd`, `AesGcmKdw_Casc5Seg_out_v6`, `AesGcmKdw.Casc5Seg.out_v6_dd`, `AesGcmKdw_Casc5Seg_out_v7`, `AesGcmKdw.Casc5Seg.out_v7_dd`, `AesGcmKdw_Casc5Seg_out_v9`, `AesGcmKdw.Casc5Seg.out_v9_dd`, `AesGcmKdw_Casc6Seg_agree`, `AesGcmKdw.Casc6Seg.agree_dd`, `AesGcmKdw_Casc6Seg_out_flags`, `AesGcmKdw.Casc6Seg.out_flags_dd`, `AesGcmKdw_Casc6Seg_out_mem`, `AesGcmKdw.Casc6Seg.out_mem_dd`, `AesGcmKdw_Casc6Seg_out_v1`, `AesGcmKdw_Casc6Seg_out_v12`, `AesGcmKdw.Casc6Seg.out_v12_dd`, `AesGcmKdw_Casc6Seg_out_v16`, `AesGcmKdw.Casc6Seg.out_v16_dd`, `AesGcmKdw_Casc6Seg_out_v17`, `AesGcmKdw.Casc6Seg.out_v17_dd`, `AesGcmKdw_Casc6Seg_out_v18`, `AesGcmKdw.Casc6Seg.out_v18_dd`, `AesGcmKdw_Casc6Seg_out_v19`, `AesGcmKdw.Casc6Seg.out_v19_dd`, `AesGcmKdw.Casc6Seg.out_v1_dd`, `AesGcmKdw_Casc6Seg_out_v20`, `AesGcmKdw.Casc6Seg.out_v20_dd`, `AesGcmKdw_Casc6Seg_out_v21`, `AesGcmKdw.Casc6Seg.out_v21_dd`, `AesGcmKdw_Casc6Seg_out_v22`, `AesGcmKdw.Casc6Seg.out_v22_dd`, `AesGcmKdw_Casc6Seg_out_v23`, `AesGcmKdw.Casc6Seg.out_v23_dd`, `AesGcmKdw_Casc6Seg_out_v24`, `AesGcmKdw.Casc6Seg.out_v24_dd`, `AesGcmKdw_Casc6Seg_out_v25`, `AesGcmKdw.Casc6Seg.out_v25_dd`, `AesGcmKdw_Casc6Seg_out_v29`, `AesGcmKdw.Casc6Seg.out_v29_dd`, `AesGcmKdw_Casc6Seg_out_v30`, `AesGcmKdw.Casc6Seg.out_v30_dd`, `AesGcmKdw_Casc6Seg_out_v31`, `AesGcmKdw.Casc6Seg.out_v31_dd`, `AesGcmKdw_Casc6Seg_out_v7`, `AesGcmKdw.Casc6Seg.out_v7_dd`, `AesGcmKdw_Casc6Seg_out_v9`, `AesGcmKdw.Casc6Seg.out_v9_dd`, `AesGcmKdw_TStartSeg_agree`, `AesGcmKdw.TStartSeg.agree_dd`, `AesGcmKdw_TStartSeg_out_flags`, `AesGcmKdw.TStartSeg.out_flags_dd`, `AesGcmKdw_TStartSeg_out_mem`, `AesGcmKdw.TStartSeg.out_mem_dd`, `AesGcmKdw_TStartSeg_out_v1`, `AesGcmKdw_TStartSeg_out_v12`, `AesGcmKdw.TStartSeg.out_v12_dd`, `AesGcmKdw_TStartSeg_out_v16`, `AesGcmKdw.TStartSeg.out_v16_dd`, `AesGcmKdw.TStartSeg.out_v1_dd`, `AesGcmKdw_TStartSeg_out_v2`, `AesGcmKdw_TStartSeg_out_v20`, `AesGcmKdw.TStartSeg.out_v20_dd`, `AesGcmKdw_TStartSeg_out_v21`, `AesGcmKdw.TStartSeg.out_v21_dd`, `AesGcmKdw_TStartSeg_out_v22`, `AesGcmKdw.TStartSeg.out_v22_dd`, `AesGcmKdw_TStartSeg_out_v23`, `AesGcmKdw.TStartSeg.out_v23_dd`, `AesGcmKdw_TStartSeg_out_v24`, `AesGcmKdw.TStartSeg.out_v24_dd`, `AesGcmKdw_TStartSeg_out_v25`, `AesGcmKdw.TStartSeg.out_v25_dd`, `AesGcmKdw_TStartSeg_out_v29`, `AesGcmKdw.TStartSeg.out_v29_dd`, `AesGcmKdw.TStartSeg.out_v2_dd`, `AesGcmKdw_TStartSeg_out_v3`, `AesGcmKdw_TStartSeg_out_v30`, `AesGcmKdw.TStartSeg.out_v30_dd`, `AesGcmKdw_TStartSeg_out_v31`, `AesGcmKdw.TStartSeg.out_v31_dd`, `AesGcmKdw.TStartSeg.out_v3_dd`, `AesGcmKdw_TStartSeg_out_v4`, `AesGcmKdw.TStartSeg.out_v4_dd`, `AesGcmKdw_TStartSeg_out_v5`, `AesGcmKdw.TStartSeg.out_v5_dd`, `AesGcmKdw_TStartSeg_out_v6`, `AesGcmKdw.TStartSeg.out_v6_dd`, `AesGcmKdw_TStartSeg_out_v7`, `AesGcmKdw.TStartSeg.out_v7_dd`, `AesGcmKdw_TStartSeg_out_v9`, `AesGcmKdw.TStartSeg.out_v9_dd`, `AesGcmKdw_TStartSeg_out_x0`, `AesGcmKdw.TStartSeg.out_x0_dd`, `AesGcmKdw_TStartSeg_out_x5`, `AesGcmKdw.TStartSeg.out_x5_dd`, `AesGcmKdw_aes10_gctr`, `AesGcmKdw.aes10_gctr_dd`, `AesGcmKdw_after_loop`, `AesGcmKdw.after_loop_dd`, `AesGcmKdw_at_of_load`, `AesGcmKdw.at_of_load_dd`, `AesGcmKdw_casc1_step`, `AesGcmKdw.casc1_step_dd`, `AesGcmKdw_casc2_step`, `AesGcmKdw.casc2_step_dd`, `AesGcmKdw_casc3_step`, `AesGcmKdw.casc3_step_dd`, `AesGcmKdw_casc4_step`, `AesGcmKdw.casc4_step_dd`, `AesGcmKdw_casc5_step`, `AesGcmKdw.casc5_step_dd`, `AesGcmKdw_casc6_step`, `AesGcmKdw.casc6_step_dd`, `AesGcmKdw_chainBody`, `AesGcmKdw.chainBody_dd`, `AesGcmKdw_ctrBlk_bytes`, `AesGcmKdw.ctrBlk_bytes_dd`, `AesGcmKdw_fin_step`, `AesGcmKdw.fin_step_dd`, `AesGcmKdw_front_run`, `AesGcmKdw.front_run_dd`, `AesGcmKdw_loop_to_tail`, `AesGcmKdw.loop_to_tail_dd`, `AesGcmKdw_out_of_ks`, `AesGcmKdw.out_of_ks_dd`, `AesGcmKdw_reachHead`, `AesGcmKdw.reachHead_dd`, `AesGcmKdw_run_mid`, `AesGcmKdw.run_mid_dd`, `AesGcmKdw_seg_ghash`, `AesGcmKdw.seg_ghash_dd`, `AesGcmKdw_stage1_step`, `AesGcmKdw.stage1_step_dd`, `AesGcmKdw_stage2_step`, `AesGcmKdw.stage2_step_dd`, `AesGcmKdw_stage3_step`, `AesGcmKdw.stage3_step_dd`, `AesGcmKdw_stage4_step`, `AesGcmKdw.stage4_step_dd`, `AesGcmKdw_stage5_step`, `AesGcmKdw.stage5_step_dd`, `AesGcmKdw_stage6_step`, `AesGcmKdw.stage6_step_dd`, `AesGcmKdw_stage7_step`, `AesGcmKdw.stage7_step_dd`, `AesGcmKdw_tstart_step` and `AesGcmKdw.tstart_step_dd`.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.SepCore
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

end Heap


end Arm64
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

end Heap

/-! ## Memory facts about `write8` -/

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

/-- `REV64 Vd.16B`. -/
def rev64 (v : BitVec 128) : BitVec 128 := revD (v.extractLsb' 64 64) ++ revD (v.truncate 64)

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Ghash.Field
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian AesGcmAllFw
open Polynomial


noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

noncomputable def poly {n : ℕ} (v : BitVec n) : (ZMod 2)[X] := polyOf v.getLsbD n

/-- The field element of a block (SP 800-38D bit order: `x_0` is the msb). -/
noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

noncomputable def Pgcm : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1

def Rc : BitVec 128 := 0xe1#128 <<< 120

def vstep (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ Rc else v >>> 1

noncomputable abbrev ι := AdjoinRoot.mk Pgcm

/-! ## twist -/


/-! ## injectivity -/


/-! ## The code side -/


def c64 : BitVec 64 := 0xc200000000000000#64


end AesGcmGh
end

section
-- module Solutions.AesGcmDebianAllKdecC.Ghash.Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

/-! ## `polyMul` -/

/-! ## `montReduce` is linear -/

/-! ## The Karatsuba form of a 256-bit product -/

/-- The 256-bit value with low product `L`, high product `H` and middle product `M`. -/
def K (L H M : BitVec 128) : BitVec 256 :=
  (hi H ++ (lo H ^^^ hi (M ^^^ L ^^^ H))) ++ ((hi L ^^^ lo (M ^^^ L ^^^ H)) ++ lo L)

/-! ## The field -/

/-! ## Products against the twisted table -/

/-! ## GHASH -/

/-- `GHASH` continued from `Y` over the blocks `cs`. -/
def G (H : BitVec 128) (Y : BitVec 128) (cs : List (BitVec 128)) : BitVec 128 :=
  cs.foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H) Y

end AesGcmGh
end

section
-- module Solutions.AesGcmDebianAllKdecC.Base.Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-- The bytes of a 32-bit word in the other order. -/
def bswap32 (w : BitVec 32) : BitVec 32 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8

/-- `REV32 .16b`: the bytes of each 32-bit lane reversed. -/
def rev32q (v : BitVec 128) : BitVec 128 :=
  bswap32 (v.extractLsb' 96 32) ++ bswap32 (v.extractLsb' 64 32) ++ bswap32 (v.extractLsb' 32 32) ++
    bswap32 (v.extractLsb' 0 32)

/-- `ADD .4s` with a vector whose only nonzero lane is the top one, holding `i`. -/
def addTop (i : BitVec 32) (w : BitVec 128) : BitVec 128 :=
  (w.extractLsb' 96 32 + i) ++ w.extractLsb' 0 96

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

/-- `Σ c_j • H^(len − j)`: the one-reduction sum of the aggregated GHASH. -/
def aggSum (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => Sp80038D.mul c (hpow H (cs.length + 1)) ^^^ aggSum H cs

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllKdecC.Base.Aes
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Fips197

/-- `AESE`'s byte permutation (ShiftRows). -/
def aesePerm (j : Nat) : Nat := [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11].getD j 0

/-- Byte `j` of `AESMC n` (`MixColumns`), in the semantics' XOR order. -/
def mcByte (n : BitVec 128) (j : Nat) : BitVec 8 :=
  let b (k : Nat) : BitVec 8 := n.extractLsb' (8 * (4 * (j / 4) + k)) 8
  match j % 4 with
  | 0 => xtimes (b 0) ^^^ (xtimes (b 1) ^^^ b 1) ^^^ b 2 ^^^ b 3
  | 1 => b 0 ^^^ xtimes (b 1) ^^^ (xtimes (b 2) ^^^ b 2) ^^^ b 3
  | 2 => b 0 ^^^ b 1 ^^^ xtimes (b 2) ^^^ (xtimes (b 3) ^^^ b 3)
  | _ => (xtimes (b 0) ^^^ b 0) ^^^ b 1 ^^^ b 2 ^^^ xtimes (b 3)


/-! ## On byte lists -/

/-- The 16 bytes of a vector register, in memory order. -/
abbrev L16 (v : BitVec 128) : List (BitVec 8) := leBytes 16 v


/-! ## The cipher -/

/-- The register `v2` after `j` full rounds (`AESE` then `AESMC` with round key `K i`). -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => evalAesOp .AESMC (evalAesOp .AESE (wst K p j) (K j)) (evalAesOp .AESE (wst K p j) (K j))

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllKdecC.Base.Agg
/-! # The eight-block GHASH of the unroll8 kernels

The kernels hold a block in a vector register with the halves swapped relative to `blockOfBytes`;
their three accumulators are, in terms of the blocks `x_j` and twisted powers `t_j`, `L = ⊕ lo x_j ⊗ lo t_j`
(register `v17`), `H = ⊕ hi x_j ⊗ hi t_j` (`v19`) and `M = ⊕ (kara x_j) ⊗ (kara t_j)` (`v18`).
`red8` is the reduction at `+0xad8 … +0xbbc` of the 128-bit kernel (and its copies). -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open AesGcmAllFw AesGcmGh Sp80038D

/-- `EXT #8` of a register with itself: the halves swapped. -/
def swap64 (v : BitVec 128) : BitVec 128 := lo v ++ hi v

/-- The reduction of the kernels: two `PMULL`s by `0xc2 << 56`, two `EXT`s, `EOR3`s. -/
def red8 (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) c64 ^^^ swap64 L
  H ^^^ pm (lo b) c64 ^^^ swap64 b

/-- The accumulators over a list of blocks, each paired with the table power it is multiplied by:
the head with `H^len`, the last with `H^1`. -/
def accL (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (twist (hpow H (cs.length + 1)))) ^^^ accL H cs
def accH (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (twist (hpow H (cs.length + 1)))) ^^^ accH H cs
def accM (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c)
      (lo (twist (hpow H (cs.length + 1))) ^^^ hi (twist (hpow H (cs.length + 1)))) ^^^
      accM H cs

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Bits
/-! The capabilities the decrypt kernels need: FP, Advanced SIMD, AES, PMULL and SHA3 (`ReqAesPmullSha3`). -/

namespace AesGcmAllFw

open Arm64

def kdBits : List V2.HwcapBit :=
  [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES, V2.Hwcap.PMULL, V2.Hwcap.SHA3]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Program
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmAllLib.program pl ex

/-! ## The environment -/

/-! ## Hooks -/

/-! ## Fetch -/

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmAllPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

/-! ## Function addresses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

def isMem : Instr → Bool
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .simdLdSt1Multi .. => true
  | _ => false

/-- The successful branch of a memory instruction; any other instruction runs as it is. -/
def eff (i : Instr) (s : State) : State :=
  match i with
  | .ldpSimd sz vt1 vt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeVReg128 vt1
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
      (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + stepBytes sz))).advancePC
  | .stpSimd sz vt1 vt2 addr =>
    (wbk (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized sz
      ((evalAddrMode s addr).1 + stepBytes sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC
  | .ldrSimd sz vt addr =>
    ((wbk s (evalAddrMode s addr).2).writeVReg128 vt
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC
  | .strSimd sz vt addr =>
    (wbk (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
      (evalAddrMode s addr).2).advancePC
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let sz := SimdMemSize.ofQ q
    let ea := s.readReg64 rn
    let total := nregs * sz.bytes
    let finish (s' : State) : State :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
        (s'.writeReg64 rn (ea + inc)).advancePC
      else s'.advancePC
    if isLoad then finish (simdLoadRegs sz s.mem nregs vt ea s)
    else finish (s.setMem (simdStoreRegs sz s.readVReg128 nregs vt ea s.mem))
  | i => execInstWithSvc id i s

/-- The accesses of `i` in `s` are permitted. -/
def Ok (i : Instr) (s : State) : Prop :=
  match i with
  | .ldpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .stpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .ldrSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | .strSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _ =>
    checkRegSPAligned s rn = true ∧
      (if isLoad then s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
       else s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
  | _ => True

/-- What every instruction of a block satisfies. -/
def Good (i : Instr) : Prop :=
  ∀ (svc : State → State) (s : State), Ok i s →
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64

/-- Every instruction of `is` needs only `kdBits` and is not the `MIDR_EL1` read. -/
def noMidr : Instr → Bool
  | .sysReg true r _ => r != V2.midrSysReg
  | _ => true

def gateOk (is : List Instr) : Bool :=
  is.all fun i => (V2.baseReqs i).all (fun b => decide (b ∈ kdBits)) && noMidr i

def chain (Q : State → Prop) : List Instr → State → Prop
  | [], s => Q s
  | i :: is, s => Ok i s ∧ chain Q is (eff i s)

/-! ## `Good` per instruction shape -/

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl


/-! ## Permissions survive stores -/

/-- `m'` permits every access that `m` permits. -/
def Mono (m m' : Memory) : Prop :=
  ∀ a n, (m.canRead a n = true → m'.canRead a n = true) ∧
    (m.canWrite a n = true → m'.canWrite a n = true)

/-- The state after running a block. -/
def runI (is : List Instr) (s : State) : State := is.foldl (fun s i => eff i s) s

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

structure Acc where
  base : Option (BitVec 5)
  off : Nat
  len : Nat
  wr : Bool

def baseVal (s : State) : Option (BitVec 5) → BitVec 64
  | some n => s.regs.regs n
  | none => s.sp

def Perm0 (s0 : State) (a : Acc) : Prop :=
  if a.wr then s0.mem.canWrite (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true
  else s0.mem.canRead (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true

/-- `s` relates to the entry state `s0`: base register `n ∈ B` has advanced by `d n`. -/
structure Rel (B : List (BitVec 5)) (s0 : State) (d : BitVec 5 → Nat) (s : State) : Prop where
  regs : ∀ n ∈ B, s.regs.regs n = s0.regs.regs n + BitVec.ofNat 64 (d n)
  sp : s.sp = s0.sp
  al : s.spAligned = true
  mono : Mono s0.mem s.mem

def One (B : List (BitVec 5)) (i : Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) → Ok i s ∧ Rel B s0 d' (eff i s)

def Sim (B : List (BitVec 5)) : List Instr → (BitVec 5 → Nat) → (BitVec 5 → Nat) → List Acc → Prop
  | [], d, d', acc => d = d' ∧ acc = []
  | i :: is, d, d', acc => ∃ d1 a1 a2, One B i d d1 a1 ∧ Sim B is d1 d' a2 ∧ acc = a1 ++ a2

/-- The `n` bytes at `b` may be read. -/
def Rd (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canRead (b + BitVec.ofNat 64 k) len = true

/-- The `n` bytes at `b` may be written. -/
def Wr (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canWrite (b + BitVec.ofNat 64 k) len = true

/-- The bytes `[b + 32, b + 224)` may be read (the table owned at `Xi + 32`; the 16 bytes after `Xi`
are not owned). -/
def RdT (m : Memory) (b : BitVec 64) : Prop :=
  ∀ k len : Nat, 32 ≤ k → k + len ≤ 224 → m.canRead (b + BitVec.ofNat 64 k) len = true

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wBody : List (BitVec 32) := [1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1310722345#32, 1310722312#32, 1846755955#32, 1310722510#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1848843528#32, 1847593925#32, 1321175006#32, 1310722378#32, 1310722444#32, 2906680602#32, 1847593926#32, 1321175006#32, 1036002421#32, 1036005496#32, 1324867888#32, 1324998929#32, 1310722411#32, 1847593927#32, 1321740594#32, 1310722477#32, 251126071#32, 251257107#32, 1321756968#32, 1324802397#32, 1311263556#32, 1311271044#32, 1324671337#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1311263554#32, 1311270978#32, 1848647217#32, 1311263553#32, 1311270945#32, 1848777992#32, 1311263552#32, 1311270912#32, 1311263586#32, 1311270978#32, 1849106035#32, 3458016817#32, 2906745116#32, 1321871741#32, 1311263591#32, 1311271143#32, 251060566#32, 1321888106#32, 1324933394#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 251191576#32, 1311263590#32, 1311271110#32, 1311263588#32, 1311271044#32, 1311263589#32, 1311271077#32, 250929524#32, 1311263587#32, 1311271011#32, 1311263584#32, 1311270912#32, 1311263585#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263618#32, 1311270978#32, 3457569395#32, 1311263620#32, 1311271044#32, 1849498954#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 1849171538#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 1322002864#32, 1311263621#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 1324736861#32, 250995029#32, 1311263559#32, 1311271143#32, 1310722543#32, 1324999048#32, 2906812699#32, 251257241#32, 3457513042#32, 1035996277#32, 1035999352#32, 1311263554#32, 1311270978#32, 1322019244#32, 1311263556#32, 1311271044#32, 1311263555#32, 1311271011#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1324868010#32, 251126199#32, 1324802507#32, 251060694#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1848647052#32, 1322133997#32, 1311263587#32, 1311271011#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263588#32, 1311271044#32, 1322150382#32, 2906877210#32, 1311263616#32, 1311270912#32, 1324933520#32, 1311263618#32, 1311270978#32, 1848450510#32, 1311263617#32, 1311270945#32, 251191704#32, 1311263622#32, 1311271110#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1324671468#32, 3457696338#32, 3457769075#32, 1311263555#32, 1311271011#32, 3456641585#32, 1311263559#32, 1311271143#32, 1311263553#32, 1311270945#32, 1324736973#32, 1311263558#32, 1311271110#32, 1311263554#32, 1311270978#32, 1311263557#32, 1311271077#32, 250929652#32, 250995157#32, 1311263552#32, 1311270912#32, 1321175006#32, 3456840241#32, 1311263556#32, 1311271044#32, 2906941724#32, 4248830288#32, 3457569395#32, 1311263589#32, 1311271077#32, 1847593940#32, 3457496658#32, 1321175006#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1311263586#32, 1311270978#32, 1311263585#32, 1311270945#32, 1847593942#32, 1311263588#32, 1311271044#32, 1846624821#32, 250667581#32, 3457240658#32, 1311263584#32, 1311270912#32, 1321175006#32, 1311263621#32, 1311271077#32, 1311263617#32, 1311270945#32, 2898338824#32, 2898340874#32, 1311263616#32, 1311270912#32, 1847593943#32, 2898342924#32, 1311263620#32, 1311271044#32, 3458029138#32, 2898344974#32, 1311263619#32, 1311271011#32, 1321175006#32, 1311263623#32, 1311271143#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263552#32, 1311263553#32, 1036003611#32, 1311263558#32, 250667601#32, 1311263554#32, 1311263559#32, 1311263556#32, 1846690389#32, 1847593945#32, 1321175006#32, 1311263555#32, 1311263557#32, 3456199969#32, 3456134400#32, 3456593383#32, 3456527814#32, 3456265538#32, 2894136384#32, 1320558273#32, 3456396676#32, 3457242739#32, 1320427136#32, 3456331107#32, 3942973471#32, 2894138434#32, 3456462245#32, 1320623842#32, 2894140484#32, 1847593924#32, 1321175006#32, 2894142534#32, 1320754979#32]
def iBody : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x14#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x17#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x19#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1b#5 0x09#5 0x01#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1b#5 0x08#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1b#5 0x0f#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1b#5 0x0e#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1b#5 0x0a#5 0x02#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x00#5 0x01#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x03#5 0x16#5 0x01#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1b#5 0x0c#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x03#5 0x14#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1b#5 0x0b#5 0x03#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x02#5 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1b#5 0x0d#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x03#5 0x17#5 0x02#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x04#5 0x05#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x06#5 0x07#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x03#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 AesGcmAllFw

def aese (k x : BitVec 128) : BitVec 128 := evalAesOp .AESE x k
def mc (y : BitVec 128) : BitVec 128 := evalAesOp .AESMC y y
/-- One full round: `AESE` then `AESMC`. -/
def rnd (k x : BitVec 128) : BitVec 128 := mc (aese k x)
def pmull (a b : BitVec 128) : BitVec 128 := evalPmull false true a b
def pmull2 (a b : BitVec 128) : BitVec 128 := evalPmull true true a b
/-- `REV32 .16b`. -/
def rev32s (vn : BitVec 128) : BitVec 128 :=
  let esize := 8 <<< (0#2).toNat
  let subLanes := 32 / esize
  let revWord (w : BitVec 32) : BitVec 32 := Id.run do
    let mut acc : BitVec 32 := 0#32
    let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
    for i in [0:subLanes] do
      let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
      acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    return acc
  let w0 := revWord (vn.extractLsb' 0 32)
  let w1 := revWord (vn.extractLsb' 32 32)
  let w2 := revWord (vn.extractLsb' 64 32)
  let w3 := revWord (vn.extractLsb' 96 32)
  w3 ++ w2 ++ w1 ++ w0
/-- `ADD .4s`. -/
def add4s (vn vm : BitVec 128) : BitVec 128 := zipSimdLanes true 32 vn vm (fun a b => a + b)
/-- `EXT #8`. -/
def ext8 (vn vm : BitVec 128) : BitVec 128 := ((vm ++ vn) >>> (8 * 8)).truncate 128
/-- `TRN1`/`TRN2 .2d` (`part` = 0, 1). -/
def trn (part : Nat) (vn vm : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for p in [0:1] do
      acc := acc ||| (getSimdLane vn 64 (2 * p + part) <<< ((2 * p) * 64))
      acc := acc ||| (getSimdLane vm 64 (2 * p + part) <<< ((2 * p + 1) * 64))
    return acc

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Sym
/-! # A symbolic executor for straight-line segments

`run` interprets a list of instructions on expressions (`E`, `A`, `M`) for the registers and the
memory; `sound` says the expressions denote what `runI` computes from the entry state.  Equations
`(run is init).map … = some …` are closed, so `decide +kernel` checks them without any
unification of machine states. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 AesGcmAllFw

/-- 64-bit values: addresses. -/
inductive A where
  | reg (n : BitVec 5)
  | add (a : A) (off : BitVec 64)
  deriving DecidableEq

mutual
/-- 128-bit values. -/
inductive E where
  | v (j : BitVec 5)
  | aese (k x : E)
  | mc (y : E)
  | pmull (a b : E)
  | pmull2 (a b : E)
  | xor (a b : E)
  | xor3 (a b c : E)
  | or (a b : E)
  | add4s (a b : E)
  | rev64 (a : E)
  | rev32 (a : E)
  | ext8 (a b : E)
  | trn (p : Nat) (a b : E)
  | q (m : M) (a : A)
  | d (m : M) (a : A)
/-- Memories. -/
inductive M where
  | init
  | w128 (m : M) (a : A) (v : E)
end

deriving instance DecidableEq for E, M

def A.den (s : State) : A → BitVec 64
  | .reg n => s.regs.regs n
  | .add a off => a.den s + off

mutual
def E.den (s : State) : E → BitVec 128
  | .v j => s.vregs.regs j
  | .aese k x => AesGcmKdw.aese (k.den s) (x.den s)
  | .mc y => AesGcmKdw.mc (y.den s)
  | .pmull a b => AesGcmKdw.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmKdw.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .add4s a b => AesGcmKdw.add4s (a.den s) (b.den s)
  | .rev64 a => AesGcmAllFw.rev64 (a.den s)
  | .rev32 a => AesGcmKdw.rev32s (a.den s)
  | .ext8 a b => AesGcmKdw.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmKdw.trn p (a.den s) (b.den s)
  | .q m a => (m.den s).read128 (a.den s)
  | .d m a => (m.den s).readSimdSized .D64 (a.den s)
def M.den (s : State) : M → Memory
  | .init => s.mem
  | .w128 m a v => (m.den s).write128 (a.den s) (v.den s)
end

structure SSt where
  v : BitVec 5 → E
  x : BitVec 5 → A
  m : M
  /-- operands of the last `SUBS`, if any -/
  f : Option (A × A)

def init : SSt := ⟨.v, .reg, .init, none⟩

def flagsDen (s : State) : Option (A × A) → PState
  | none => s.pstate
  | some (a, b) => (AddWithCarry64 (a.den s) (~~~(b.den s)) true).2

def SSt.setV (σ : SSt) (d : BitVec 5) (e : E) : SSt := { σ with v := upd σ.v d e }
def SSt.setX (σ : SSt) (n : BitVec 5) (a : A) : SSt := { σ with x := upd σ.x n a }

/-- One instruction; `none` on a shape that is not supported. -/
def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .aes .AESE d n => some (σ.setV d (.aese (σ.v n) (σ.v d)))
  | .aes .AESMC d n => if d = n then some (σ.setV d (.mc (σ.v n))) else none
  | .simdPmull false true m n d => some (σ.setV d (.pmull (σ.v n) (σ.v m)))
  | .simdPmull true true m n d => some (σ.setV d (.pmull2 (σ.v n) (σ.v m)))
  | .cryptoSha3FourReg false m a n d => some (σ.setV d (.xor3 (σ.v n) (σ.v m) (σ.v a)))
  | .simdThreeSame true true 0#2 m 3#5 n d => some (σ.setV d (.xor (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 3#5 n d => some (σ.setV d (.or (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 16#5 n d => some (σ.setV d (.add4s (σ.v n) (σ.v m)))
  | .simdTwoRegMisc true false 0#2 0#5 n d => some (σ.setV d (.rev64 (σ.v n)))
  | .simdTwoRegMisc true true 0#2 0#5 n d => some (σ.setV d (.rev32 (σ.v n)))
  | .simdExt true m 8#4 n d => some (σ.setV d (.ext8 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 2#3 n d => some (σ.setV d (.trn 0 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 6#3 n d => some (σ.setV d (.trn 1 (σ.v n) (σ.v m)))
  | .ldrSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (.add (σ.x n) off)))
  | .ldrSimd .D64 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.d σ.m (.add (σ.x n) off)))
  | .ldpSimd .Q128 a b (.Offset (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setV a (.q σ.m (.add (σ.x n) off))).setV b (.q σ.m (.add (.add (σ.x n) off) 16#64)))
  | .ldpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) off)).setV a (.q σ.m (σ.x n))).setV b
        (.q σ.m (.add (σ.x n) 16#64)))
  | .stpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v b) }).setX n
        (.add (σ.x n) off))
  | .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0 =>
    if n = 31#5 ∨ k = 31#5 then none else some { σ with f := some (σ.x n, σ.x k) }
  | _ => none

def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => (sstep i σ).bind (run is)

structure Agree (s0 s : State) (σ : SSt) : Prop where
  v : ∀ j, s.vregs.regs j = (σ.v j).den s0
  x : ∀ n, s.regs.regs n = (σ.x n).den s0
  m : s.mem = σ.m.den s0
  f : s.pstate = flagsDen s0 σ.f

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.BodyRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Body`
(function offsets 0x390 to 0x7f4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.BodySeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def sym : SSt := (run iBody init).getD init

end AesGcmKdw.BodySeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.BodyMath
/-! # The main loop body of the 128-bit decrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's input ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- Round key `i`. -/
def rk (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * i))
/-- The state after `j` full rounds. -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => rnd (K j) (wst K p j)
/-- AES-128 as the kernel computes it. -/
def aes10 (K : Nat → BitVec 128) (p : BitVec 128) : BitVec 128 := aese (K 9) (wst K p 9) ^^^ K 10
/-- `v30` advanced `n` times by `v31`. -/
def ctrN (s : State) : Nat → BitVec 128
  | 0 => s.vregs.regs 30#5
  | n + 1 => add4s (ctrN s n) (s.vregs.regs 31#5)
/-- The counter block built from `ctrN s n`. -/
def ctr (s : State) (n : Nat) : BitVec 128 := rev32s (ctrN s n)
/-- Input block `i`. -/
def pt (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * i))
/-- The counter block used for block `i` of this iteration. -/
def cb (s : State) (i : Nat) : BitVec 128 :=
  if i < 5 then s.vregs.regs (BitVec.ofNat 5 i) else ctr s (i - 5)
/-- Output block `i`. -/
def ct (s : State) (i : Nat) : BitVec 128 := pt s i ^^^ aes10 (rk s) (cb s i)

/-- `n` blocks written one after the other at `a`. -/
def writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) : Nat → Memory
  | 0 => m
  | n + 1 => (writeBlocks m a f n).write128 (a + BitVec.ofNat 64 (16 * n)) (f n)

/-! ## GHASH -/

def swap64 (v : BitVec 128) : BitVec 128 := lo v ++ hi v
/-- `Σ lo c ⊗ lo t` over pairs (block, table entry). -/
def accL : List (BitVec 128 × BitVec 128) → BitVec 128
  | [] => 0
  | p :: ps => pm (lo p.1) (lo p.2) ^^^ accL ps
def accH : List (BitVec 128 × BitVec 128) → BitVec 128
  | [] => 0
  | p :: ps => pm (hi p.1) (hi p.2) ^^^ accH ps
/-- The Karatsuba middle sum over pairs (block, middle table half). -/
def accM : List (BitVec 128 × BitVec 64) → BitVec 128
  | [] => 0
  | p :: ps => pm (lo p.1 ^^^ hi p.1) p.2 ^^^ accM ps
/-- The reduction (`AesGcmKdec.red8` for `k = 0xc2 << 56`). -/
def red8 (k : BitVec 64) (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) k ^^^ swap64 L
  H ^^^ pm (lo b) k ^^^ swap64 b

/-- The table entry at offset `o` from `x3`. -/
def tab (s : State) (o : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o)
/-- The block held by `v(8+j)`. -/
def blk (s : State) (j : Nat) : BitVec 128 := swap64 (AesGcmAllFw.rev64 (s.vregs.regs (BitVec.ofNat 5 (8 + j))))
/-- The eight blocks, the first one absorbing the accumulator `v19`. -/
def blk' (s : State) (j : Nat) : BitVec 128 := if j = 0 then s.vregs.regs 19#5 ^^^ blk s 0 else blk s j
def powOff : List Nat := [208, 176, 160, 128, 112, 80, 64, 32]
def pows (s : State) : List (BitVec 128 × BitVec 128) :=
  powOff.zipIdx.map fun p => (blk' s p.2, tab s p.1)
def mids (s : State) : List (BitVec 128 × BitVec 64) :=
  [(blk' s 0, hi (tab s 192)), (blk' s 1, lo (tab s 192)), (blk' s 2, hi (tab s 144)),
   (blk' s 3, lo (tab s 144)), (blk' s 4, hi (tab s 96)), (blk' s 5, lo (tab s 96)),
   (blk' s 6, hi (tab s 48)), (blk' s 7, lo (tab s 48))]
/-- The reduction constant loaded from `x10`. -/
def redc (s : State) : BitVec 64 := lo (s.mem.readSimdSized .D64 (s.regs.regs 10#5))

/-- The first block as the kernel holds it. -/
def x0 (s : State) : BitVec 128 :=
  AesGcmAllFw.rev64 (s.vregs.regs 8#5) ^^^ ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)
def kL (s : State) : BitVec 128 :=
  pmull2 (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kH (s : State) : BitVec 128 :=
  pmull (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kM (s : State) : BitVec 128 :=
  pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) (tab s 48) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) (tab s 48)

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wCasc1 : List (BitVec 32) := [4043407551#32, 1319509191#32, 251716627#32, 251716625#32, 1319443622#32, 1319378053#32, 1319312484#32, 1319246915#32, 1319181346#32, 251716626#32, 1858045918#32]
def iCasc1 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x060#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x13#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x02#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKdw.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKdw

/-- Insert the 64-bit lane `e` (low bits) at lane `i`. -/
def setLane (d : BitVec 128) (i : Nat) (e : BitVec 128) : BitVec 128 :=
  (d &&& ~~~(((1#128 <<< 64) - 1#128) <<< (i * 64))) ||| (e <<< (i * 64))

/-- `BIF`: keep `d` where `m` is set, take `n` elsewhere. -/
def vbif (d n m : BitVec 128) : BitVec 128 := d ^^^ ((d ^^^ n) &&& ~~~m)

/-- `EOR` on the low halves (`.8b`). -/
def xor8 (a b : BitVec 128) : BitVec 128 := ((a ^^^ b).truncate 64).zeroExtend 128

/-- Lane-wise 32-bit subtraction. -/
def sub4s (vn vm : BitVec 128) : BitVec 128 :=
  Arm64.zipSimdLanes true 32 vn vm (fun a b => a - b)

namespace T

open Arm64 AesGcmAllFw

/-- `CSEL` after `CMP x, y`. -/
def csel64 (c : Arm64.CondCode) (x y a b : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds c (Arm64.AddWithCarry64 x (~~~y) true).2 = true then a else b

/-- 64-bit values. -/
inductive A where
  | reg (n : BitVec 5)
  | sp
  | lit (v : BitVec 64)
  | add (a : A) (off : BitVec 64)
  | addr (a b : A)
  | sub (a b : A)
  | and (a b : A)
  | lsr (a : A) (k : Nat)
  | lsrv (a b : A)
  | csel (c : CondCode) (x y a b : A)
  deriving DecidableEq

mutual
/-- 128-bit values. -/
inductive E where
  | v (j : BitVec 5)
  | zero
  | aese (k x : E)
  | mc (y : E)
  | pmull (a b : E)
  | pmull2 (a b : E)
  | xor (a b : E)
  | xor8 (a b : E)
  | xor3 (a b c : E)
  | or (a b : E)
  | and (a b : E)
  | bif (d n m : E)
  | add4s (a b : E)
  | sub4s (a b : E)
  | rev64 (a : E)
  | rev32 (a : E)
  | ext8 (a b : E)
  | trn (p : Nat) (a b : E)
  | insX (i : Nat) (x : A) (d : E)
  | insE (i j : Nat) (n d : E)
  | q (m : M) (a : A)
  | d (m : M) (a : A)
/-- Memories. -/
inductive M where
  | init
  | w128 (m : M) (a : A) (v : E)
end

deriving instance DecidableEq for E, M

def A.den (s : State) : A → BitVec 64
  | .reg n => s.regs.regs n
  | .sp => s.sp
  | .lit v => v
  | .add a off => a.den s + off
  | .addr a b => a.den s + b.den s
  | .sub a b => a.den s - b.den s
  | .and a b => a.den s &&& b.den s
  | .lsr a k => a.den s >>> k
  | .lsrv a b => a.den s >>> ((b.den s).toNat % 64)
  | .csel c x y a b => csel64 c (x.den s) (y.den s) (a.den s) (b.den s)

mutual
def E.den (s : State) : E → BitVec 128
  | .v j => s.vregs.regs j
  | .zero => 0#128
  | .aese k x => AesGcmKdw.aese (k.den s) (x.den s)
  | .mc y => AesGcmKdw.mc (y.den s)
  | .pmull a b => AesGcmKdw.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmKdw.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor8 a b => AesGcmKdw.xor8 (a.den s) (b.den s)
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .and a b => a.den s &&& b.den s
  | .bif d n m => AesGcmKdw.vbif (d.den s) (n.den s) (m.den s)
  | .add4s a b => AesGcmKdw.add4s (a.den s) (b.den s)
  | .sub4s a b => AesGcmKdw.sub4s (a.den s) (b.den s)
  | .rev64 a => AesGcmAllFw.rev64 (a.den s)
  | .rev32 a => AesGcmKdw.rev32s (a.den s)
  | .ext8 a b => AesGcmKdw.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmKdw.trn p (a.den s) (b.den s)
  | .insX i x d => setLane (d.den s) i (((x.den s).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))
  | .insE i j n d => setLane (d.den s) i (getSimdLane (n.den s) 64 j)
  | .q m a => (m.den s).read128 (a.den s)
  | .d m a => (m.den s).readSimdSized .D64 (a.den s)
def M.den (s : State) : M → Memory
  | .init => s.mem
  | .w128 m a v => (m.den s).write128 (a.den s) (v.den s)
end

structure SSt where
  v : BitVec 5 → E
  x : BitVec 5 → A
  m : M
  /-- operands of the last `SUBS`, if any -/
  f : Option (A × A)

def init : SSt := ⟨.v, .reg, .init, none⟩

def flagsDen (s : State) : Option (A × A) → PState
  | none => s.pstate
  | some (a, b) => (AddWithCarry64 (a.den s) (~~~(b.den s)) true).2

def SSt.setV (σ : SSt) (d : BitVec 5) (e : E) : SSt := { σ with v := upd σ.v d e }
def SSt.setX (σ : SSt) (n : BitVec 5) (a : A) : SSt := { σ with x := upd σ.x n a }

/-- One instruction; `none` on a shape that is not supported. -/
def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .aes .AESE d n => some (σ.setV d (.aese (σ.v n) (σ.v d)))
  | .aes .AESMC d n => if d = n then some (σ.setV d (.mc (σ.v n))) else none
  | .simdPmull false true m n d => some (σ.setV d (.pmull (σ.v n) (σ.v m)))
  | .simdPmull true true m n d => some (σ.setV d (.pmull2 (σ.v n) (σ.v m)))
  | .cryptoSha3FourReg false m a n d => some (σ.setV d (.xor3 (σ.v n) (σ.v m) (σ.v a)))
  | .simdThreeSame true true 0#2 m 3#5 n d => some (σ.setV d (.xor (σ.v n) (σ.v m)))
  | .simdThreeSame false true 0#2 m 3#5 n d => some (σ.setV d (.xor8 (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 3#5 n d => some (σ.setV d (.or (σ.v n) (σ.v m)))
  | .simdThreeSame true false 0#2 m 3#5 n d => some (σ.setV d (.and (σ.v n) (σ.v m)))
  | .simdThreeSame true true 3#2 m 3#5 n d => some (σ.setV d (.bif (σ.v d) (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 16#5 n d => some (σ.setV d (.add4s (σ.v n) (σ.v m)))
  | .simdThreeSame true true 2#2 m 16#5 n d => some (σ.setV d (.sub4s (σ.v n) (σ.v m)))
  | .simdTwoRegMisc true false 0#2 0#5 n d => some (σ.setV d (.rev64 (σ.v n)))
  | .simdTwoRegMisc true true 0#2 0#5 n d => some (σ.setV d (.rev32 (σ.v n)))
  | .simdExt true m 8#4 n d => some (σ.setV d (.ext8 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 2#3 n d => some (σ.setV d (.trn 0 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 6#3 n d => some (σ.setV d (.trn 1 (σ.v n) (σ.v m)))
  | .simdImmShift true false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdImmShift false false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdInsDup true false 24#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 1 (σ.x n) (σ.v d)))
  | .simdInsDup true false 8#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 0 (σ.x n) (σ.v d)))
  | .simdInsDup true true 8#5 8#4 n d => some (σ.setV d (.insE 0 1 (σ.v n) (σ.v d)))
  | .simdInsDup true true 24#5 0#4 n d => some (σ.setV d (.insE 1 0 (σ.v n) (σ.v d)))
  | .ldrSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (.add (σ.x n) off)))
  | .ldrSimd .D64 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.d σ.m (.add (σ.x n) off)))
  | .ldrSimd .Q128 t (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setX n (.add (σ.x n) off)).setV t (.q σ.m (σ.x n)))
  | .strSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (.add (σ.x n) off) (σ.v t) }
  | .ldpSimd .Q128 a b (.Offset (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setV a (.q σ.m (.add (σ.x n) off))).setV b (.q σ.m (.add (.add (σ.x n) off) 16#64)))
  | .ldpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) off)).setV a (.q σ.m (σ.x n))).setV b
        (.q σ.m (.add (σ.x n) 16#64)))
  | .stpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v b) }).setX n
        (.add (σ.x n) off))
  | .simdLdSt1Multi true true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (σ.x n)))
  | .simdLdSt1Multi false true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (σ.x n) (σ.v t) }
  | .simdLdSt1Multi false true _ 1 (.gpr n) true 31#5 t =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 σ.m (σ.x n) (σ.v t) }).setX n (.add (σ.x n) 16#64))
  | .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0 =>
    if n = 31#5 ∨ k = 31#5 then none else some { σ with f := some (σ.x n, σ.x k) }
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.addr (σ.x n) (σ.x k)))
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR 3 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      some (σ.setX d (.addr (σ.x n) (.lsr (σ.x k) 3)))
  | .addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (σ.x n) (σ.x k)))
  | .addSubShift .W64 .SUB (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (.lit 0#64) (σ.x k)))
  | .addSubImm .W64 .SUBS .xzr (.gpr n) imm false =>
    if n = 31#5 then none else some { σ with f := some (σ.x n, .lit (imm.zeroExtend 64)) }
  | .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else
      some (σ.setX d (.sub (σ.x n) (.lit (imm.zeroExtend 64))))
  | .addSubImm .W64 .ADD (.gpr d) .sp imm false =>
    if d = 31#5 then none else some (σ.setX d (.add .sp (imm.zeroExtend 64)))
  | .logicalImm .W64 .AND (.gpr d) (.gpr n) mask =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.and (σ.x n) (.lit mask)))
  | .logicalShift .W64 .ORR (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (σ.x k))
  | .logicalShift .W64 .ORN (.gpr d) .xzr .xzr .LSL 0 =>
    if d = 31#5 then none else some (σ.setX d (.lit (~~~(0#64))))
  | .moveWide .W64 .MOVZ (.gpr d) imm k =>
    if d = 31#5 then none else some (σ.setX d (.lit ((imm.zeroExtend 64) <<< k)))
  | .dataProc2 .W64 .LSRV (.gpr d) (.gpr n) (.gpr k) =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.lsrv (σ.x n) (σ.x k)))
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (σ.x k)))
      | none => none
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) .xzr c =>
    if d = 31#5 ∨ n = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (.lit 0#64)))
      | none => none
  | _ => none

def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => (sstep i σ).bind (run is)

structure Agree (s0 s : State) (σ : SSt) : Prop where
  v : ∀ j, s.vregs.regs j = (σ.v j).den s0
  x : ∀ n, s.regs.regs n = (σ.x n).den s0
  m : s.mem = σ.m.den s0
  f : s.pstate = flagsDen s0 σ.f
  sp : s.sp = s0.sp

end T
end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc1`
(function offsets 0xc18 to 0xc44) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Casc1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iCasc1 T.init).getD T.init

end AesGcmKdw.Casc1Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wCasc2 : List (BitVec 32) := [4043391167#32, 1858045918#32, 1319509191#32, 1319443622#32, 1319378053#32, 1319312484#32, 1319181347#32]
def iCasc2 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x050#12 false) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x03#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc2`
(function offsets 0xc48 to 0xc64) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Casc2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iCasc2 T.init).getD T.init

end AesGcmKdw.Casc2Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wCasc3 : List (BitVec 32) := [4043374783#32, 1319509191#32, 1319443622#32, 1319378053#32, 1319181348#32, 1858045918#32]
def iCasc3 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x040#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc3`
(function offsets 0xc68 to 0xc80) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Casc3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iCasc3 T.init).getD T.init

end AesGcmKdw.Casc3Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wCasc4 : List (BitVec 32) := [1858045918#32, 1319509191#32, 1319443622#32, 1319181349#32, 4043358399#32]
def iCasc4 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x05#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x030#12 false) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc4`
(function offsets 0xc84 to 0xc98) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Casc4Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iCasc4 T.init).getD T.init

end AesGcmKdw.Casc4Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wCasc5 : List (BitVec 32) := [1858045918#32, 1319509191#32, 4043342015#32, 1035999352#32, 1319181350#32]
def iCasc5 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x06#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc5`
(function offsets 0xc9c to 0xcb0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Casc5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iCasc5 T.init).getD T.init

end AesGcmKdw.Casc5Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wCasc6 : List (BitVec 32) := [4043325631#32, 1319181351#32, 1858045918#32]
def iCasc6 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x010#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc6`
(function offsets 0xcb4 to 0xcc0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Casc6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iCasc6 T.init).getD T.init

end AesGcmKdw.Casc6Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wCasc7 : List (BitVec 32) := [1858045918#32, 1035996277#32]
def iCasc7 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Casc7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc7`
(function offsets 0xcc4 to 0xccc) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Casc7Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iCasc7 T.init).getD T.init

end AesGcmKdw.Casc7Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Ends
/-! # The ends of the 128-bit decrypt kernel: the entry branch 0x0..0x8 and 0xf28..`ret`.
0x8..0x2c (`iPro`) has decode and `Good` facts only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wPro : List (BitVec 32) := [1840981992#32, 3544448041#32, 2852389872#32, 2852455400#32, 1828794346#32, 1828861932#32, 1828929518#32, 3539484677#32]
def iPro : List Instr :=
  (.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64)) ::
  (.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0xc200#16 48) :: []

def wEpi : List (BitVec 32) := [1832988650#32, 1833056236#32, 1833123822#32, 1824860136#32]
def iEpi : List Instr :=
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64)) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wFin : List (BitVec 32) := [2453674017#32, 3506569249#32, 3405841377#32, 2856256486#32, 2453674017#32, 2596349126#32, 4043374655#32, 2856256487#32, 2592518381#32, 2594156750#32, 1310203328#32, 1309154720#32, 1035995252#32, 1846821524#32, 1279291482#32, 1310727465#32, 1310722344#32, 1848646920#32, 1324671260#32, 1846035728#32, 1849433649#32, 774381072#32, 1860181836#32, 250995216#32, 1275097164#32, 250929434#32, 1848647250#32, 4248830288#32, 1849302643#32, 1848843822#32, 250667573#32, 1846624817#32, 1848516178#32, 3457242706#32, 250667601#32, 1846690386#32, 3457304179#32, 1846755955#32, 1310722675#32, 1275097203#32, 1847593950#32, 1031799326#32, 2852717536#32]
def iFin : List Instr :=
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x11#5 0x0e#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x15#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x12#5 0x11#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.FinRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Fin`
(function offsets 0xe7c to 0xf28) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.FinSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iFin T.init).getD T.init

end AesGcmKdw.FinSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.HeadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wHead : List (BitVec 32) := [2432762858#32, 2852717541#32, 1279291904#32, 2906680602#32, 3506439333#32, 3535798319#32, 1325458463#32, 1310203391#32, 1279291507#32, 1846755955#32, 1310722675#32, 1847592990#32, 1311263552#32, 1311270912#32, 1321175006#32, 1847593921#32, 1321175006#32, 2457460901#32, 1847593922#32, 1321175006#32, 1311263553#32, 1311270945#32, 1847593923#32, 1321175006#32, 1311263584#32, 1311270912#32, 1311263585#32, 1311270945#32, 1847593924#32, 1321175006#32, 1847593925#32, 1321175006#32, 1311263554#32, 1311270978#32, 1847593926#32, 1321175006#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1847593927#32, 1311263558#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263559#32, 1311271143#32, 2906745116#32, 1311263590#32, 1311271110#32, 1311263589#32, 1311271077#32, 1311263588#32, 1311271044#32, 1311263591#32, 1311271143#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263618#32, 1311270978#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263617#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263554#32, 1311270978#32, 2906812699#32, 1311263557#32, 1311271077#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263555#32, 1311271011#32, 1311263553#32, 1311270945#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1311263556#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263585#32, 1311270945#32, 1311263587#32, 1311271011#32, 1311263589#32, 1311271077#32, 1311263588#32, 1311271044#32, 1311263586#32, 1311270978#32, 2906877210#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263555#32, 1311271011#32, 1311263554#32, 1311270978#32, 1311263616#32, 1311270912#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263558#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 2906941724#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 2332033189#32, 1321175006#32, 1311263622#32, 1311271110#32, 1311263616#32, 1311270912#32, 1311263617#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263620#32, 1311271044#32, 1311263552#32, 1311263553#32, 1311263558#32, 1036003611#32, 1311263556#32, 1311263555#32, 1311263554#32, 1311263557#32, 1311263559#32, 2336295940#32, 3942973471#32]
def iHead : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32) ::
  (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x00#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.HeadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x31c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iHead T.init).getD T.init

end AesGcmKdw.HeadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

/-! ## Writing -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.TailChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wTail : List (BitVec 32) := [1310722411#32, 1846755955#32, 1310722312#32, 1310722378#32, 1847593925#32, 2906680602#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1848843528#32, 1310722345#32, 1321175006#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1310722477#32, 1310722444#32, 1310722510#32, 1036002421#32, 1036005496#32, 1847593926#32, 1321175006#32, 1324867888#32, 251257107#32, 1324998929#32, 1321740594#32, 1321756968#32, 1324802397#32, 251126071#32, 1324671337#32, 1311263552#32, 1311270912#32, 1848647217#32, 1311263556#32, 1311271044#32, 1848777992#32, 251060566#32, 1847593927#32, 1311263555#32, 1311271011#32, 3458016817#32, 1321871741#32, 1321888106#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1324933394#32, 251191576#32, 250929524#32, 1311263586#32, 1311270978#32, 1311263559#32, 1311271143#32, 1311263558#32, 1311271110#32, 1849106035#32, 1849498954#32, 1849171538#32, 1311263590#32, 1311271110#32, 1311263588#32, 1311271044#32, 1311263589#32, 1311271077#32, 2906745116#32, 3457569395#32, 1324736861#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1311263585#32, 1311270945#32, 250995029#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1311263584#32, 1311270912#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 3457513042#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 1311263618#32, 1311270978#32, 1311263620#32, 1311271044#32, 1322002864#32, 1311263623#32, 1311271143#32, 1311263617#32, 1311270945#32, 1311263621#32, 1311271077#32, 1311263619#32, 1311271011#32, 1324999048#32, 251257241#32, 1322019244#32, 2906812699#32, 1310722543#32, 1311263558#32, 1311271110#32, 1035996277#32, 1035999352#32, 1324868010#32, 251126199#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 1322133997#32, 1324802507#32, 251060694#32, 1322150382#32, 1311263556#32, 1311271044#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263553#32, 1311270945#32, 1311263557#32, 1311271077#32, 1848647052#32, 3456641585#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1848450510#32, 1311263589#32, 1311271077#32, 1324933520#32, 1311263585#32, 1311270945#32, 1311263590#32, 1311271110#32, 1311263588#32, 1311271044#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 251191704#32, 1324671468#32, 1324736973#32, 250995157#32, 2906877210#32, 3457696338#32, 1311263622#32, 1311271110#32, 4248830288#32, 250929652#32, 3457769075#32, 1311263616#32, 1311270912#32, 1311263618#32, 1311270978#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263617#32, 1311270945#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 3457496658#32, 3457569395#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 3456840241#32, 1311263557#32, 1311271077#32, 1311263552#32, 1311270912#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263588#32, 1311271044#32, 3457240658#32, 2906941724#32, 250667581#32, 1311263587#32, 1311271011#32, 1846624821#32, 1311263589#32, 1311271077#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 3458029138#32, 1036003611#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 250667601#32, 1311263622#32, 1311271110#32, 1846690389#32, 1311263618#32, 1311270978#32, 1311263617#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263558#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 3457242739#32, 1321175006#32, 1311263554#32, 1311263555#32, 1311263557#32, 1311263552#32, 1311263556#32, 1311263553#32, 1311263559#32]
def iTail : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.TailRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Tail`
(function offsets 0x7f8 to 0xbe0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.TailSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def sym : SSt := (run iTail init).getD init

end AesGcmKdw.TailSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes10` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-- The eight bytes of `d` reversed. -/
def byteRev64 (d : BitVec 64) : BitVec 64 :=
  d.extractLsb' 0 8 ++ d.extractLsb' 8 8 ++ d.extractLsb' 16 8 ++ d.extractLsb' 24 8 ++
    d.extractLsb' 32 8 ++ d.extractLsb' 40 8 ++ d.extractLsb' 48 8 ++ d.extractLsb' 56 8

/-! ## The counter -/

/-- `v31`: one in the top lane. -/
def oneTop : BitVec 128 := 1#32 ++ 0#96

/-- The raw counter (`v30` form) of message block `j`, `c0` being the register loaded from `ivec`. -/
def rawCtr (c0 : BitVec 128) (j : Nat) : BitVec 128 :=
  AesGcmKdec.addTop (BitVec.ofNat 32 j) (AesGcmKdec.rev32q c0)
/-- The counter block of message block `j`, as a register. -/
def ctrBlk (c0 : BitVec 128) (j : Nat) : BitVec 128 := rev32s (rawCtr c0 j)

/-! ## The cipher -/

/-- The round keys `K` hold the key schedule of `key`. -/
def KeysOk (key : List (BitVec 8)) (K : Nat → BitVec 128) : Prop :=
  ∀ j, j ≤ 10 → leBytes 16 (K j) = ((expandedKey key).drop (16 * j)).take 16

/-! ## The table -/

/-- The table values the segments read, by offset from `x3 = Xi`. -/
structure TabOk (H : BitVec 128) (T : Nat → BitVec 128) : Prop where
  p1 : T 32 = twist (hpow H 1)
  k12 : T 48 = kara (twist (hpow H 2)) ++ kara (twist (hpow H 1))
  p2 : T 64 = twist (hpow H 2)
  p3 : T 80 = twist (hpow H 3)
  k34 : T 96 = kara (twist (hpow H 4)) ++ kara (twist (hpow H 3))
  p4 : T 112 = twist (hpow H 4)
  p5 : T 128 = twist (hpow H 5)
  k56 : T 144 = kara (twist (hpow H 6)) ++ kara (twist (hpow H 5))
  p6 : T 160 = twist (hpow H 6)
  p7 : T 176 = twist (hpow H 7)
  k78 : T 192 = kara (twist (hpow H 8)) ++ kara (twist (hpow H 7))
  p8 : T 208 = twist (hpow H 8)

/-- The block bytes held by `v(8+j)`, as a GCM block. -/
def gblk (s : State) (j : Nat) : BitVec 128 :=
  blockOfBytes (leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (8 + j))))

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmAllFw

structure WOk (m0 m : Memory) : Prop where
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoopInv
/-! # The invariant of the main loop of the 128-bit decrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks decrypted and written, the last eight input blocks still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- Offset of the kernel in the text block. -/
def fnOff : Nat := 35808

structure LG where
  inp : BitVec 64
  out : BitVec 64
  xiP : BitVec 64
  keyP : BitVec 64
  cP : BitVec 64
  /-- number of blocks -/
  N : Nat
  key : List (BitVec 8)
  ks : List (BitVec 8)
  x : List (BitVec 8)
  H : BitVec 128
  xi : List (BitVec 8)
  ivb : List (BitVec 8)
  /-- the register loaded from `ivec` -/
  c0 : BitVec 128
  /-- registers and `sp` at the loop (only `x0`, `x2` change) -/
  r0 : BitVec 5 → BitVec 64
  sp0 : BitVec 64

/-- The output of the whole call. -/
def LG.y (g : LG) : List (BitVec 8) := gctr g.key (blockOfBytes g.ivb) g.x
/-- Number of eight-block batches before the tail. -/
def LG.B (g : LG) : Nat := (g.N - 1) / 8
/-- GHASH after the first `j` input (ciphertext) blocks. -/
def LG.acc (g : LG) (j : Nat) : BitVec 128 :=
  G g.H (blockOfBytes g.xi) ((chunks16 (g.x.take (16 * j))).map blockOfBytes)

/-- The range `[a, a + n)` does not meet the output. -/
def LG.Disj (g : LG) (a : BitVec 64) (i : Nat) : Prop :=
  ∀ j, j < 16 * g.N → a + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j

structure Layout (g : LG) (m0 : Memory) : Prop where
  keyLen : g.key.length = 16
  sched : KeySchedOk g.key g.ks
  xLen : g.x.length = 16 * g.N
  bound : 16 * g.N ≤ 2 ^ 36
  hsigned : g.inp.toInt + 16 * g.N ≤ 2 ^ 63
  c0_iv : leBytes 16 g.c0 = g.ivb
  inR : Readable m0 g.inp g.x
  outW : Wr m0 g.out (16 * g.N)
  outR : ∀ j, j < 16 * g.N → (m0.perm (g.out + BitVec.ofNat 64 j)).r = true
  /-- in place or separate buffers -/
  sep : ∀ i j, i < 16 * g.N → j < 16 * g.N →
    g.inp + BitVec.ofNat 64 i = g.out + BitVec.ofNat 64 j → i = j
  keyR : Rd m0 g.keyP 176
  keys : KeysOk g.key (fun j => m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j)))
  keyD : ∀ i, i < 176 → g.Disj g.keyP i
  tabR : RdT m0 g.xiP
  tab : TabOk g.H (fun o => m0.read128 (g.xiP + BitVec.ofNat 64 o))
  tabD : ∀ i, 32 ≤ i → i < 224 → g.Disj g.xiP i
  cR : Rd m0 g.cP 8
  cVal : m0.read64 g.cP = AesGcmGh.c64
  cD : ∀ i, i < 8 → g.Disj g.cP i

/-- Memory after the first `k` output blocks have been written. -/
structure MemAt (g : LG) (m0 m : Memory) (k : Nat) : Prop where
  frame : ∀ a, (∀ j, j < 16 * k → a ≠ g.out + BitVec.ofNat 64 j) → m.cells a = m0.cells a
  mono : Mono m0 m
  perm : ∀ a, m.perm a = m0.perm a
  written : Readable m g.out (g.y.take (16 * k))
  /-- stores only: `isAnon` kept, `lazyFree` never set -/
  wok : WOk m0 m

structure At (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (off k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + off)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  x3 : g.r0 3#5 = g.xiP
  x5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  x8 : g.r0 8#5 = g.keyP
  x10 : g.r0 10#5 = g.cP
  ge8 : 8 ≤ k
  /-- counter blocks of message blocks `k … k+4` -/
  ctr : ∀ j, j < 5 → s.vregs.regs (BitVec.ofNat 5 j) = ctrBlk g.c0 (k + j)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 5)
  v31 : s.vregs.regs 31#5 = oneTop
  /-- input blocks `k-8 … k-1`, not yet hashed -/
  ct : ∀ j, j < 8 → leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (8 + j))) =
    (g.x.drop (16 * (k - 8 + j))).take 16
  /-- GHASH of the first `k-8` input blocks -/
  v19 : s.vregs.regs 19#5 = g.acc (k - 8)
  mem : MemAt g m0 s.mem k

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Loop
/-! # The main loop of the 128-bit decrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The state at `+0xbe0`, the entry of the tail. -/
structure AtTail (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3040)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  /-- GHASH of all `k` output blocks written so far -/
  v19 : s.vregs.regs 19#5 = g.acc k
  /-- `v0`–`v7`: blocks `k … k+7` up to the last `AESE`; the output block is
  `input ^^^ v ^^^ K 10` -/
  keystream : ∀ j, j < 8 → ∀ p : BitVec 128, k + j < g.N →
    leBytes 16 (p ^^^ (s.vregs.regs (BitVec.ofNat 5 j) ^^^
      m0.read128 (g.keyP + BitVec.ofNat 64 160))) =
      gctr g.key (incN (k + j) (blockOfBytes g.ivb)) (leBytes 16 p)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 8)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k
  /-- the segment's entry state, for the registers not listed here (`TailRegs`) -/
  prev : ∃ e, At pl ex g m0 2040 k e ∧ s.vregs = (runI iTail e).vregs

end

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Iface
/-! # Interfaces of the dec-128 proof (q500; mirrors q499's enc-128 interface)

The run of `unroll8_eor3_aes_gcm_dec_128_kernel` on `N ≥ 1` blocks is cut into
* `prologue_run`: `+0x8 … +0x2c` (frame push, `x9 = len`, `x16 = ivec`, `x8 = key`, the
  modulo constant `0xc2 << 56` stored at `sp + 0x40`);
* `front_run`: `+0x2c` to the loop entry `+0x390` (`At 912 8`), the prepretail `+0x7f8`
  (`At 2040 8`), or, for `N ≤ 8`, the tail `+0xbe0` (`TailIn 0`);
* the main loop (`Loop.lean`, `loop_to_tail`), then `tailIn_of_atTail`;
* `tail_run`: from `TailIn k` (`1 ≤ N - k ≤ 8`) to `AtEnd` at `+0xf28` (the epilogue; in the decrypt kernel `+0xf20` stores `ivec` and `+0xf24` sets `x0`);
* the epilogue and the contract (`Main.lean`).

`LG.r0` are the general registers at the loop (only `x0`, `x2` change between `+0x390` and
`+0xf28` apart from the scratch registers of the tail); `REnv` says what they hold. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- The general registers at the loop (`g.r0`), relative to the registers `R` after the prologue. -/
structure REnv (g : LG) (ivP : BitVec 64) (R : BitVec 5 → BitVec 64) : Prop where
  r1 : g.r0 1#5 = BitVec.ofNat 64 (128 * g.N)
  r3 : g.r0 3#5 = g.xiP
  r4 : g.r0 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  r8 : g.r0 8#5 = g.keyP
  r9 : g.r0 9#5 = BitVec.ofNat 64 (16 * g.N)
  r10 : g.r0 10#5 = g.cP
  r16 : g.r0 16#5 = ivP
  /-- `x19 … x30` (and `x31`) as after the prologue -/
  hi : ∀ r : BitVec 5, 19 ≤ r.toNat → g.r0 r = R r

/-- Memory facts beyond `Layout` that the end of the run needs: `Xi` and `ivec` writable, disjoint
from the output and from each other. -/
structure MEnv (g : LG) (m0 : Memory) (ivP : BitVec 64) : Prop where
  N1 : 1 ≤ g.N
  xiW : Wr m0 g.xiP 16
  xiR : Rd m0 g.xiP 16
  ivW : Wr m0 ivP 16
  ivR : Rd m0 ivP 16
  xiD : ∀ i, i < 16 → g.Disj g.xiP i
  ivD : ∀ i, i < 16 → g.Disj ivP i
  xiv : ∀ i j, i < 16 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  /-- the counter register is the `ivec` block -/
  c0 : g.c0 = m0.read128 ivP

/-- The state at `+0xbe0`, the entry of the tail, with `k` blocks done: `AtTail` with the round
key 10 in `v27` in place of the link to the loop. -/
structure TailIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3040)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  /-- GHASH of the first `k` input blocks -/
  v19 : s.vregs.regs 19#5 = g.acc k
  /-- `v0`–`v7`: blocks `k … k+7` up to the last `AESE`; the output block is
  `input ^^^ v ^^^ K 10` -/
  keystream : ∀ j, j < 8 → ∀ p : BitVec 128, k + j < g.N →
    leBytes 16 (p ^^^ (s.vregs.regs (BitVec.ofNat 5 j) ^^^
      m0.read128 (g.keyP + BitVec.ofNat 64 160))) =
      gctr g.key (incN (k + j) (blockOfBytes g.ivb)) (leBytes 16 p)
  v27 : s.vregs.regs 27#5 = m0.read128 (g.keyP + BitVec.ofNat 64 160)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 8)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k

/-- The state at `+0xf28` (the epilogue): everything written, `x0 = |x|`. -/
structure AtEnd (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (ivP : BitVec 64) (R : BitVec 5 → BitVec 64) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3880)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N)
  hi : ∀ r : BitVec 5, 19 ≤ r.toNat → s.regs.regs r = R r
  /-- only output, `Xi` and `ivec` bytes changed -/
  frame : ∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
    (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ ivP + BitVec.ofNat 64 j) →
    s.mem.cells a = m0.cells a
  perm : ∀ a, s.mem.perm a = m0.perm a
  wok : WOk m0 s.mem
  out : Readable s.mem g.out g.y
  xi : Readable s.mem g.xiP (bytesOfBlock (g.acc g.N))
  iv : Readable s.mem ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb)))

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The state after the prologue (`+0x2c`), from the state `s` at `+0x8`. -/
structure AtPro (pl : Placement) (ex : String → Option (State → State)) (s t : State) : Prop where
  pc : t.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)
  run : t.status = .Running
  code : (P pl ex).CodeLoaded t.mem
  sp : t.sp = s.sp - 80#64
  al : t.spAligned = true
  regs : t.regs.regs = upd (upd (upd (upd s.regs.regs 9#5 (s.regs.regs 1#5 >>> 3)) 16#5
    (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)) 5#5 0xc200000000000000#64
  vregs : t.vregs.regs = s.vregs.regs
  /-- only the 80 bytes below `sp` changed -/
  frame : ∀ a, (∀ j, j < 80 → a ≠ s.sp - 80#64 + BitVec.ofNat 64 j) → t.mem.cells a = s.mem.cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  wok : WOk s.mem t.mem
  /-- the saved `d8 … d15` (`sp - 80 + 8 j`) and the modulo constant at `sp - 80 + 64` -/
  saved : ∀ j, j < 8 → t.mem.read64 (s.sp - 80#64 + BitVec.ofNat 64 (8 * j)) =
    (s.vregs.regs (BitVec.ofNat 5 (8 + j))).truncate 64
  cst : t.mem.read64 (s.sp - 80#64 + 64#64) = AesGcmGh.c64
  zero : t.mem.read64 (s.sp - 80#64 + 72#64) = 0#64

end

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.FrontHead
/-! # The head `+0x2c … +0x31c` of the dec-128 kernel in mathematical form (q500, `Front`)

Blocks `0 … 7` up to the last `AESE` (counters `ivec + j`), `v19` the byte-reversed `Xi`, the counter
`v30`, the increment `v31`, the round key 10 in `v27`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- `v31` as the head builds it. -/
def hone : BitVec 128 :=
  setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))

/-- The head's counter register advanced `n` times. -/
def hctrN (s : State) : Nat → BitVec 128
  | 0 => rev32s (s.mem.read128 (s.regs.regs 16#5))
  | n + 1 => add4s (hctrN s n) hone

/-- The counter block of block `j` in the head. -/
def hcb (s : State) (j : Nat) : BitVec 128 :=
  if j = 0 then s.mem.read128 (s.regs.regs 16#5) else rev32s (hctrN s j)

/-! ## The head's values as counters, keystream and `Xi` -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wLoad : List (BitVec 32) := [2898338824#32, 3456134400#32, 3456199969#32, 2894136384#32, 1847593920#32, 1321175006#32, 2898340874#32, 2898342924#32, 1847593921#32, 1321175006#32, 2898344974#32, 3456331107#32, 3456265538#32, 2894138434#32, 1847593922#32, 1321175006#32, 3456527814#32, 1847593923#32, 1321175006#32, 3456396676#32, 3456462245#32, 2894140484#32, 3456593383#32, 2894142534#32, 1847593924#32, 3942973471#32, 1321175006#32]
def iLoad : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1b#5 0x08#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1b#5 0x09#5 0x01#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x00#5 0x01#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1b#5 0x0b#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1b#5 0x0a#5 0x02#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x02#5 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1b#5 0x0e#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1b#5 0x0c#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1b#5 0x0d#5 0x05#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x04#5 0x05#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1b#5 0x0f#5 0x07#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x06#5 0x07#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Load`
(function offsets 0x320 to 0x38c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.LoadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iLoad T.init).getD T.init

end AesGcmKdw.LoadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.FrontLoad
/-! # The load segment `+0x320 … +0x38c` of the dec-128 kernel in mathematical form (q500)

The first eight input blocks loaded into `v8`–`v15` and the eight output blocks written; blocks
`2 … 7` are loaded after the first two stores, so the facts take as hypothesis `hR` that those
reads see the entry memory (`W2` is the memory after the first two stores). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- Output block `j` of the load segment. -/
def lct (s : State) (j : Nat) : BitVec 128 :=
  pt s j ^^^ s.vregs.regs (BitVec.ofNat 5 j) ^^^ s.vregs.regs 27#5

/-- The memory after the first two stores. -/
def W2 (s : State) : Memory :=
  Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))

/-- The reads of blocks `2 … 7` see the entry memory. -/
def LoadR (s : State) : Prop :=
  ∀ j, 2 ≤ j → j < 8 → (W2 s).read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * j)) = pt s j

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Front
/-! # The front of the dec-128 kernel: `+0x2c` to the loop, the prepretail or the tail (q500)

`Head` (`+0x2c … +0x31c`), the branch at `+0x31c` (to the tail `+0xbe0` when `N ≤ 8`), `Load`
(`+0x320 … +0x38c`) and the branch at `+0x38c` (to the prepretail `+0x7f8` when `B = 1`).
`FrontH` collects what the head establishes; `tailIn_of` and `at_of_load` build the targets. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- The round keys in `m0`. -/
def kf (g : LG) (m0 : Memory) (j : Nat) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j))

/-- The state after the head (registers, vector registers, memory, `sp`). -/
structure FrontH (g : LG) (m0 : Memory) (u : State) : Prop where
  x0 : u.regs.regs 0#5 = g.inp
  x2 : u.regs.regs 2#5 = g.out
  xr : ∀ r, u.regs.regs r = g.r0 r
  r3 : g.r0 3#5 = g.xiP
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  r8 : g.r0 8#5 = g.keyP
  r10 : g.r0 10#5 = g.cP
  mem : u.mem = m0
  sp : u.sp = g.sp0
  al : u.spAligned = true
  ks : ∀ j, j < 8 → u.vregs.regs (BitVec.ofNat 5 j) =
    aese (kf g m0 9) (wst (kf g m0) (ctrBlk g.c0 j) 9)
  v27 : u.vregs.regs 27#5 = kf g m0 10
  v30 : u.vregs.regs 30#5 = rawCtr g.c0 8
  v31 : u.vregs.regs 31#5 = oneTop
  v19 : u.vregs.regs 19#5 = g.acc 0

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.FrontPro
/-! # The prologue `+0x8 … +0x2c` of the dec-128 kernel (q500, `prologue_run`)

Ported from the encrypt disproof's `K128/Prologue.lean` (same eight instructions and the `stp x5,
xzr`); the memory is tracked as pairs of 64-bit stores `fpw` below `sp`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-- Two 64-bit stores at `b + o` and `b + o + 8` (one `stp`). -/
def fpw (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) : Memory :=
  (m.write64 (b + BitVec.ofNat 64 o) x).write64 (b + BitVec.ofNat 64 (o + 8)) y

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Call
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll VerifiedLibraries.Musl

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

/-! ## Calls -/

/-! ## Hooks -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.GlueBack
/-! # The footprint comes back (port of `AesGcmDebianCtKenc/Frame.lean`, `Back.lean`)

`Dlt W m₀ m`: `m` has the permissions and anonymous bits of `m₀`, sets no new lazy-free byte, and
has the same bytes outside `W`. A run that changes only bytes of owned regions leaves a memory
satisfying the same separating conjunction with new contents of those regions (`back1`, `back4`).
Also: distinct pieces of a separating conjunction do not overlap (`disj_*`), and owned bytes that
are `Readable` as `y` hold `y` (`bytes_eq_of_readable`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmAllFw

/-- `a` is one of the `n` bytes at `b`. -/
def InR (b : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := ∃ i, i < n ∧ a = b + BitVec.ofNat 64 i

structure Dlt (W : BitVec 64 → Prop) (m0 m : Memory) : Prop where
  perm : ∀ a, m.perm a = m0.perm a
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true
  out : ∀ a, ¬ W a → m.read8 a = m0.read8 a ∧ m.isLazyFree a = m0.isLazyFree a

/-- Copy the `n` bytes at `a` of `src` into `m`. -/
def copy (src m : Memory) (a : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (copy src m a n).write8 (a + BitVec.ofNat 64 n) (src.read8 (a + BitVec.ofNat 64 n))

/-! ## Disjointness of the pieces -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.GluePre
/-! # The memory of the contract in a normal form

`Shape`: the four owned regions the kernel writes (output buffer, `Xi`, `ivec`, the 80-byte stack
frame) first, then the separate input (if any), the table, the key schedule and the frame `F`.
`pre_shape` brings `bulkMem ∗ stackFrame ∗ F` into it, `post_of_shape` takes it back to the
postcondition's form. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-- The input when it is a separate buffer. -/
def inPart : Option Bool → BitVec 64 → List (BitVec 8) → SepProp
  | none, _, _ => emp
  | some ro, inp, x => bytesIn ro inp x

def Shape (io : Option Bool) (inp out xiP ivP keyP fr : BitVec 64) (roH roK : Bool)
    (x ks buf xi ivb st : List (BitVec 8)) (H : BitVec 128) (F : SepProp) : SepProp :=
  (out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
    bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.GlueLayout
/-! # `Layout`, `MEnv` and the tail's three extra facts from a memory in `Shape` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-- The facts the run needs of the memory `m0` after the prologue. -/
structure GFacts (g : LG) (m0 : Memory) (ivP fr : BitVec 64) : Prop where
  L : Layout g m0
  M : MEnv g m0 ivP
  hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  houtR : Rd m0 g.out (16 * g.N)
  xi : Readable m0 g.xiP g.xi
  frO : ∀ i j, i < 80 → j < 16 * g.N → fr + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j
  frX : ∀ i j, i < 80 → j < 16 → fr + BitVec.ofNat 64 i ≠ g.xiP + BitVec.ofNat 64 j
  frI : ∀ i j, i < 80 → j < 16 → fr + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wBody : List (BitVec 32) := [1310722345#32, 2906680602#32, 1846755955#32, 1310722312#32, 1847593925#32, 1321175006#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1310722444#32, 1310722411#32, 1848843528#32, 1847593926#32, 1321175006#32, 1310722477#32, 1847593927#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263556#32, 1311271044#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 251257107#32, 1324867888#32, 2906745116#32, 1311263590#32, 1311271110#32, 251126071#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1324998929#32, 1311263586#32, 1311270978#32, 1311263588#32, 1311271044#32, 1321740594#32, 1310722378#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1036002421#32, 1036005496#32, 1321756968#32, 1848647217#32, 1324671337#32, 1324802397#32, 1848777992#32, 1849106035#32, 1311263622#32, 1311271110#32, 1311263618#32, 1311270978#32, 250929524#32, 3458016817#32, 1311263617#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263620#32, 1311271044#32, 1311263616#32, 1311270912#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1311263621#32, 1311271077#32, 1311263554#32, 1311270978#32, 251060566#32, 1321871741#32, 1321888106#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 2906812699#32, 1849498954#32, 3457569395#32, 1311263553#32, 1311270945#32, 1322002864#32, 1321175006#32, 1324736861#32, 1324933394#32, 251191576#32, 1311263557#32, 1311271077#32, 250995029#32, 1324999048#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1849171538#32, 1311263589#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 1311263619#32, 1311271011#32, 1311263621#32, 1311271077#32, 2906877210#32, 1311263623#32, 1311271143#32, 1310722543#32, 1311263620#32, 1311271044#32, 3457513042#32, 1311263617#32, 1311270945#32, 251257241#32, 1322019244#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263616#32, 1311270912#32, 1310722510#32, 1035996277#32, 1035999352#32, 1324868010#32, 251126199#32, 1311263552#32, 1311270912#32, 1848647052#32, 1322133997#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1324802507#32, 1311263555#32, 1311271011#32, 1311263553#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263590#32, 1311271110#32, 1311263557#32, 1311271077#32, 1324933520#32, 3456641585#32, 3457769075#32, 251060694#32, 1322150382#32, 1311263556#32, 1311271044#32, 1311263589#32, 1311271077#32, 2906941724#32, 1311263587#32, 1311271011#32, 1848450510#32, 251191704#32, 1311263585#32, 1311270945#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263591#32, 1311271143#32, 3457696338#32, 1324736973#32, 1324671468#32, 250995157#32, 4248830288#32, 250929652#32, 1311263618#32, 1311270978#32, 1311263621#32, 1311271077#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 1311263619#32, 1311271011#32, 3457569395#32, 1311263620#32, 1311271044#32, 1311263617#32, 1311270945#32, 1311263622#32, 1311271110#32, 3456840241#32, 1847593940#32, 1321175006#32, 1311263557#32, 1311271077#32, 3457496658#32, 1311263553#32, 1311270945#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 2907009307#32, 3457240658#32, 2898338824#32, 1311263554#32, 1311270978#32, 1311263552#32, 1311270912#32, 2898340874#32, 1847593942#32, 250667581#32, 1321175006#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 1846624821#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 2898342924#32, 1847593943#32, 1321175006#32, 3458029138#32, 1311263584#32, 1311270912#32, 1311263585#32, 1311270945#32, 1036005658#32, 2898344974#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263616#32, 1846690389#32, 1311263617#32, 1311263586#32, 1311270978#32, 1311263622#32, 1311263619#32, 3456133376#32, 1847593945#32, 1311263589#32, 1311271077#32, 1311263620#32, 1311263618#32, 1321175006#32, 1311263623#32, 1311263621#32, 250667601#32, 3456198945#32, 2894136384#32, 3456330083#32, 3456264514#32, 3456592359#32, 2894138434#32, 3456461221#32, 3457242739#32, 1320754979#32, 3456395652#32, 2894140484#32, 3942973471#32, 3456526790#32, 2894142534#32, 1320427136#32, 1320558273#32, 1320623842#32, 1847593924#32, 1321175006#32]
def iBody : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x16#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1a#5 0x08#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1a#5 0x09#5 0x01#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x00#5 0x01#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1a#5 0x0b#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1a#5 0x0a#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1a#5 0x0f#5 0x07#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x02#5 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1a#5 0x0d#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1a#5 0x0c#5 0x04#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x04#5 0x05#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1a#5 0x0e#5 0x06#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x06#5 0x07#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x03#5 0x14#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x03#5 0x16#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x03#5 0x17#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.BodyRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Body`
(function offsets 0x418 to 0x900) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.BodySeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw192

def sym : SSt := (run iBody init).getD init

end AesGcmKdw192.BodySeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.BodyMath
/-! # The main loop body of the 192-bit decrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's input ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 AesGcmAllFw AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- Round key `i`. -/
def rk (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * i))
/-- The state after `j` full rounds. -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => rnd (K j) (wst K p j)
/-- AES-192 as the kernel computes it. -/
def aes12 (K : Nat → BitVec 128) (p : BitVec 128) : BitVec 128 := aese (K 11) (wst K p 11) ^^^ K 12
/-- `v30` advanced `n` times by `v31`. -/
def ctrN (s : State) : Nat → BitVec 128
  | 0 => s.vregs.regs 30#5
  | n + 1 => add4s (ctrN s n) (s.vregs.regs 31#5)
/-- The counter block built from `ctrN s n`. -/
def ctr (s : State) (n : Nat) : BitVec 128 := rev32s (ctrN s n)
/-- Input block `i`. -/
def pt (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * i))
/-- The counter block used for block `i` of this iteration. -/
def cb (s : State) (i : Nat) : BitVec 128 :=
  if i < 5 then s.vregs.regs (BitVec.ofNat 5 i) else ctr s (i - 5)
/-- Output block `i`. -/
def ct (s : State) (i : Nat) : BitVec 128 := pt s i ^^^ aes12 (rk s) (cb s i)

/-- `n` blocks written one after the other at `a`. -/
def writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) : Nat → Memory
  | 0 => m
  | n + 1 => (writeBlocks m a f n).write128 (a + BitVec.ofNat 64 (16 * n)) (f n)

/-! ## GHASH -/

def swap64 (v : BitVec 128) : BitVec 128 := lo v ++ hi v
/-- `Σ lo c ⊗ lo t` over pairs (block, table entry). -/
def accL : List (BitVec 128 × BitVec 128) → BitVec 128
  | [] => 0
  | p :: ps => pm (lo p.1) (lo p.2) ^^^ accL ps
def accH : List (BitVec 128 × BitVec 128) → BitVec 128
  | [] => 0
  | p :: ps => pm (hi p.1) (hi p.2) ^^^ accH ps
/-- The Karatsuba middle sum over pairs (block, middle table half). -/
def accM : List (BitVec 128 × BitVec 64) → BitVec 128
  | [] => 0
  | p :: ps => pm (lo p.1 ^^^ hi p.1) p.2 ^^^ accM ps
/-- The reduction (`AesGcmKdec.red8` for `k = 0xc2 << 56`). -/
def red8 (k : BitVec 64) (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) k ^^^ swap64 L
  H ^^^ pm (lo b) k ^^^ swap64 b

/-- The table entry at offset `o` from `x3`. -/
def tab (s : State) (o : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o)
/-- The block held by `v(8+j)`. -/
def blk (s : State) (j : Nat) : BitVec 128 := swap64 (AesGcmAllFw.rev64 (s.vregs.regs (BitVec.ofNat 5 (8 + j))))
/-- The eight blocks, the first one absorbing the accumulator `v19`. -/
def blk' (s : State) (j : Nat) : BitVec 128 := if j = 0 then s.vregs.regs 19#5 ^^^ blk s 0 else blk s j
def powOff : List Nat := [208, 176, 160, 128, 112, 80, 64, 32]
def pows (s : State) : List (BitVec 128 × BitVec 128) :=
  powOff.zipIdx.map fun p => (blk' s p.2, tab s p.1)
def mids (s : State) : List (BitVec 128 × BitVec 64) :=
  [(blk' s 0, hi (tab s 192)), (blk' s 1, lo (tab s 192)), (blk' s 2, hi (tab s 144)),
   (blk' s 3, lo (tab s 144)), (blk' s 4, hi (tab s 96)), (blk' s 5, lo (tab s 96)),
   (blk' s 6, hi (tab s 48)), (blk' s 7, lo (tab s 48))]
/-- The reduction constant loaded from `x10`. -/
def redc (s : State) : BitVec 64 := lo (s.mem.readSimdSized .D64 (s.regs.regs 10#5))

/-- The first block as the kernel holds it. -/
def x0 (s : State) : BitVec 128 :=
  AesGcmAllFw.rev64 (s.vregs.regs 8#5) ^^^ ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)
def kL (s : State) : BitVec 128 :=
  pmull2 (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kH (s : State) : BitVec 128 :=
  pmull (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kM (s : State) : BitVec 128 :=
  pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) (tab s 48) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) (tab s 48)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc1 : List (BitVec 32) := [1319509191#32, 251716625#32, 1858045918#32, 1319443622#32, 1319378053#32, 1319312484#32, 4043407551#32, 251716627#32, 1319246915#32, 1319181346#32, 251716626#32]
def iCasc1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x060#12 false) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x02#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x12#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc1`
(function offsets 0xda8 to 0xdd4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Casc1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iCasc1 T.init).getD T.init

end AesGcmKdw192.Casc1Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc2 : List (BitVec 32) := [1319509191#32, 1319443622#32, 1319378053#32, 1319312484#32, 1319181347#32, 1858045918#32, 4043391167#32]
def iCasc2 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x050#12 false) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc2`
(function offsets 0xdd8 to 0xdf4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Casc2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iCasc2 T.init).getD T.init

end AesGcmKdw192.Casc2Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc3 : List (BitVec 32) := [1319509191#32, 1319443622#32, 1319378053#32, 1319181348#32, 4043374783#32, 1858045918#32]
def iCasc3 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x04#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x040#12 false) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc3`
(function offsets 0xdf8 to 0xe10) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Casc3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iCasc3 T.init).getD T.init

end AesGcmKdw192.Casc3Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc4 : List (BitVec 32) := [1858045918#32, 1319509191#32, 1319443622#32, 1319181349#32, 4043358399#32]
def iCasc4 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x05#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x030#12 false) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc4`
(function offsets 0xe14 to 0xe28) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Casc4Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iCasc4 T.init).getD T.init

end AesGcmKdw192.Casc4Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc5 : List (BitVec 32) := [1858045918#32, 1319509191#32, 4043342015#32, 1319181350#32, 1035999352#32]
def iCasc5 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc5`
(function offsets 0xe2c to 0xe40) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Casc5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iCasc5 T.init).getD T.init

end AesGcmKdw192.Casc5Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc6 : List (BitVec 32) := [1858045918#32, 1319181351#32, 4043325631#32]
def iCasc6 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x07#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x010#12 false) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc6`
(function offsets 0xe44 to 0xe50) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Casc6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iCasc6 T.init).getD T.init

end AesGcmKdw192.Casc6Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc7 : List (BitVec 32) := [1858045918#32, 1035996277#32]
def iCasc7 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Casc7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc7`
(function offsets 0xe54 to 0xe5c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Casc7Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iCasc7 T.init).getD T.init

end AesGcmKdw192.Casc7Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Ends
/-! # The ends of the 192-bit decrypt kernel: the entry branch 0x0..0x8 and 0xf28..`ret`.
0x8..0x2c (`iPro`) has decode and `Good` facts only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wPro : List (BitVec 32) := [1840981992#32, 3544448041#32, 2852389872#32, 2852455400#32, 1828794346#32, 1828861932#32, 1828929518#32, 3539484677#32]
def iPro : List Instr :=
  (.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64)) ::
  (.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0xc200#16 48) :: []

def wEpi : List (BitVec 32) := [1832988650#32, 1833056236#32, 1833123822#32, 1824860136#32]
def iEpi : List Instr :=
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64)) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wFin : List (BitVec 32) := [1847593950#32, 2453674017#32, 3506569249#32, 1031799326#32, 3405841377#32, 2856256486#32, 2453674017#32, 2856256487#32, 2596349126#32, 4043374655#32, 2592518381#32, 2594156750#32, 1035995252#32, 1846821524#32, 1310203328#32, 1279291482#32, 1309154720#32, 1310727465#32, 1860181836#32, 1310722344#32, 1275097164#32, 1848646920#32, 1846035728#32, 250929434#32, 774381072#32, 1324671260#32, 1849302643#32, 250995216#32, 1849433649#32, 1848843822#32, 1848647250#32, 4248830288#32, 250667573#32, 1846624817#32, 1848516178#32, 3457242706#32, 250667601#32, 1846690386#32, 3457304179#32, 1846755955#32, 1310722675#32, 1275097203#32, 2852717536#32]
def iFin : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x11#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x15#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x12#5 0x11#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.FinRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Fin`
(function offsets 0x100c to 0x10b8) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.FinSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iFin T.init).getD T.init

end AesGcmKdw192.FinSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.HeadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wHead : List (BitVec 32) := [2432762858#32, 2852717541#32, 1279291904#32, 1279291507#32, 3535798319#32, 1325458463#32, 1310203391#32, 1847592990#32, 1321175006#32, 1847593921#32, 1321175006#32, 1847593922#32, 1321175006#32, 1847593923#32, 1321175006#32, 1847593924#32, 1321175006#32, 1847593925#32, 1321175006#32, 2906680602#32, 1847593926#32, 1321175006#32, 1847593927#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 1311263556#32, 1311271044#32, 2906745116#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 1311263590#32, 1311271110#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263621#32, 1311271077#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263620#32, 1311271044#32, 1311263622#32, 1311271110#32, 1311263559#32, 1311271143#32, 2906812699#32, 1311263554#32, 1311270978#32, 1311263557#32, 1311271077#32, 1311263552#32, 1311270912#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263558#32, 1311271110#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263589#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1311263621#32, 1311271077#32, 1311263588#32, 1311271044#32, 1311263622#32, 1311271110#32, 2906877210#32, 1311263616#32, 1311270912#32, 1311263620#32, 1311271044#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 1311263618#32, 1311270978#32, 1311263623#32, 1311271143#32, 3506439333#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1311263559#32, 1311271143#32, 1311263554#32, 1311270978#32, 2906941724#32, 1321175006#32, 1311263587#32, 1311271011#32, 1311263591#32, 1311271143#32, 1311263586#32, 1311270978#32, 1311263585#32, 1311270945#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263584#32, 1311270912#32, 1311263589#32, 1311271077#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 2457460901#32, 1311263623#32, 1311271143#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 2336295940#32, 1311263558#32, 1311271110#32, 1279291507#32, 1846755955#32, 1310722675#32, 2907009307#32, 1311263552#32, 1311270912#32, 2332033189#32, 1311263553#32, 1311270945#32, 1311263559#32, 1311271143#32, 1311263556#32, 1311271044#32, 3942973471#32, 1311263555#32, 1311271011#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263587#32, 1311271011#32, 1311263585#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263586#32, 1311270978#32, 1311263590#32, 1311271110#32, 1311263589#32, 1311271077#32, 1036005658#32, 1311263616#32, 1311263617#32, 1311263620#32, 1311263622#32, 1311263621#32, 1311263623#32, 1311263618#32, 1311263619#32]
def iHead : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32) ::
  (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x00#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.HeadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x3a4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iHead T.init).getD T.init

end AesGcmKdw192.HeadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.TailChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wTail : List (BitVec 32) := [2906680602#32, 1847593925#32, 1321175006#32, 1036004471#32, 1847018231#32, 1036006521#32, 1847149369#32, 1310722312#32, 1846755955#32, 1310722411#32, 1847593926#32, 1321175006#32, 1848843528#32, 1310722378#32, 1310722345#32, 1036001396#32, 1846821524#32, 1036003446#32, 1846952662#32, 1847593927#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263554#32, 1311270978#32, 1324867888#32, 1311263556#32, 1311271044#32, 1324998929#32, 1311263553#32, 1311270945#32, 1311263590#32, 1311271110#32, 1311263559#32, 1311271143#32, 2906745116#32, 1311263588#32, 1311271044#32, 1324802397#32, 251060566#32, 251126071#32, 1848647217#32, 1311263587#32, 1311271011#32, 251257107#32, 1311263591#32, 1311271143#32, 1311263584#32, 1311270912#32, 1321740594#32, 1321756968#32, 1324671337#32, 1311263586#32, 1311270978#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1036002421#32, 1036005496#32, 1311263619#32, 1311271011#32, 1848777992#32, 1311263622#32, 1311271110#32, 1310722477#32, 250929524#32, 3458016817#32, 1311263620#32, 1311271044#32, 1311263621#32, 1311271077#32, 1321871741#32, 1311263555#32, 1311271011#32, 1311263623#32, 1311271143#32, 1311263616#32, 1311270912#32, 1311263618#32, 1311270978#32, 1321888106#32, 1324933394#32, 1311263617#32, 1311270945#32, 251191576#32, 1311263557#32, 1311271077#32, 1849498954#32, 1849106035#32, 1311263559#32, 1311271143#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 3457569395#32, 2906812699#32, 1311263552#32, 1311270912#32, 1035998327#32, 1847018231#32, 1036000377#32, 1847149369#32, 1324736861#32, 250995029#32, 1035995252#32, 1846821524#32, 1035997302#32, 1846952662#32, 1849171538#32, 1311263554#32, 1311270978#32, 1310722543#32, 3457513042#32, 1310722444#32, 1311263589#32, 1311271077#32, 1311263588#32, 1311271044#32, 1311263553#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263585#32, 1311270945#32, 1311263590#32, 1311271110#32, 1311263591#32, 1311271143#32, 1310722510#32, 1035996277#32, 1035999352#32, 1322002864#32, 1311263623#32, 1311271143#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 2906877210#32, 1311263622#32, 1311271110#32, 1311263621#32, 1311271077#32, 1324802507#32, 1324999048#32, 251060694#32, 1311263620#32, 1311271044#32, 251257241#32, 1322019244#32, 1324868010#32, 251126199#32, 1322133997#32, 1311263616#32, 1311270912#32, 1322150382#32, 1311263619#32, 1311271011#32, 1848647052#32, 1311263556#32, 1311271044#32, 1311263554#32, 1311270978#32, 1848450510#32, 1311263553#32, 1311270945#32, 1311263559#32, 1311271143#32, 1324933520#32, 251191704#32, 1311263552#32, 1311270912#32, 1324736973#32, 1311263557#32, 1311271077#32, 1324671468#32, 3457696338#32, 1311263588#32, 1311271044#32, 3457769075#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1311263589#32, 1311271077#32, 2906941724#32, 250995157#32, 1311263586#32, 1311270978#32, 4248830288#32, 3456641585#32, 250929652#32, 1311263585#32, 1311270945#32, 1311263591#32, 1311271143#32, 1311263590#32, 1311271110#32, 3456840241#32, 3457569395#32, 3457496658#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 3457240658#32, 1846624821#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263623#32, 1311271143#32, 1311263617#32, 1311270945#32, 1311263619#32, 1311271011#32, 250667581#32, 1311263616#32, 1311270912#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 2907009307#32, 3458029138#32, 1311263559#32, 1311271143#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263556#32, 1311271044#32, 250667601#32, 1036005658#32, 1846690389#32, 1311263586#32, 1311270978#32, 1311263589#32, 1311271077#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263590#32, 1311271110#32, 1311263591#32, 1311271143#32, 1311263616#32, 3457242739#32, 1311263621#32, 1311263618#32, 1311263587#32, 1311271011#32, 1311263585#32, 1311270945#32, 1311263622#32, 1311263620#32, 1321175006#32, 1311263619#32, 1311263617#32, 1311263623#32]
def iTail : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.TailRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Tail`
(function offsets 0x904 to 0xd70) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.TailSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw192

def sym : SSt := (run iTail init).getD init

end AesGcmKdw192.TailSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes12` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-- The eight bytes of `d` reversed. -/
def byteRev64 (d : BitVec 64) : BitVec 64 :=
  d.extractLsb' 0 8 ++ d.extractLsb' 8 8 ++ d.extractLsb' 16 8 ++ d.extractLsb' 24 8 ++
    d.extractLsb' 32 8 ++ d.extractLsb' 40 8 ++ d.extractLsb' 48 8 ++ d.extractLsb' 56 8

/-! ## The counter -/

/-- `v31`: one in the top lane. -/
def oneTop : BitVec 128 := 1#32 ++ 0#96

/-- The raw counter (`v30` form) of message block `j`, `c0` being the register loaded from `ivec`. -/
def rawCtr (c0 : BitVec 128) (j : Nat) : BitVec 128 :=
  AesGcmKdec.addTop (BitVec.ofNat 32 j) (AesGcmKdec.rev32q c0)
/-- The counter block of message block `j`, as a register. -/
def ctrBlk (c0 : BitVec 128) (j : Nat) : BitVec 128 := rev32s (rawCtr c0 j)

/-! ## The cipher -/

/-- The round keys `K` hold the key schedule of `key`. -/
def KeysOk (key : List (BitVec 8)) (K : Nat → BitVec 128) : Prop :=
  ∀ j, j ≤ 12 → leBytes 16 (K j) = ((expandedKey key).drop (16 * j)).take 16

/-! ## The table -/

/-- The table values the segments read, by offset from `x3 = Xi`. -/
structure TabOk (H : BitVec 128) (T : Nat → BitVec 128) : Prop where
  p1 : T 32 = twist (hpow H 1)
  k12 : T 48 = kara (twist (hpow H 2)) ++ kara (twist (hpow H 1))
  p2 : T 64 = twist (hpow H 2)
  p3 : T 80 = twist (hpow H 3)
  k34 : T 96 = kara (twist (hpow H 4)) ++ kara (twist (hpow H 3))
  p4 : T 112 = twist (hpow H 4)
  p5 : T 128 = twist (hpow H 5)
  k56 : T 144 = kara (twist (hpow H 6)) ++ kara (twist (hpow H 5))
  p6 : T 160 = twist (hpow H 6)
  p7 : T 176 = twist (hpow H 7)
  k78 : T 192 = kara (twist (hpow H 8)) ++ kara (twist (hpow H 7))
  p8 : T 208 = twist (hpow H 8)

/-- The block bytes held by `v(8+j)`, as a GCM block. -/
def gblk (s : State) (j : Nat) : BitVec 128 :=
  blockOfBytes (leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (8 + j))))

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

structure WOk (m0 m : Memory) : Prop where
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.LoopInv
/-! # The invariant of the main loop of the 192-bit decrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks decrypted and written, the last eight input blocks still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

/-- Offset of the kernel in the text block. -/
def fnOff : Nat := 44032

structure LG where
  inp : BitVec 64
  out : BitVec 64
  xiP : BitVec 64
  keyP : BitVec 64
  cP : BitVec 64
  /-- number of blocks -/
  N : Nat
  key : List (BitVec 8)
  ks : List (BitVec 8)
  x : List (BitVec 8)
  H : BitVec 128
  xi : List (BitVec 8)
  ivb : List (BitVec 8)
  /-- the register loaded from `ivec` -/
  c0 : BitVec 128
  /-- registers and `sp` at the loop (only `x0`, `x2` change) -/
  r0 : BitVec 5 → BitVec 64
  sp0 : BitVec 64

/-- The output of the whole call. -/
def LG.y (g : LG) : List (BitVec 8) := gctr g.key (blockOfBytes g.ivb) g.x
/-- Number of eight-block batches before the tail. -/
def LG.B (g : LG) : Nat := (g.N - 1) / 8
/-- GHASH after the first `j` input (ciphertext) blocks. -/
def LG.acc (g : LG) (j : Nat) : BitVec 128 :=
  G g.H (blockOfBytes g.xi) ((chunks16 (g.x.take (16 * j))).map blockOfBytes)

/-- The range `[a, a + n)` does not meet the output. -/
def LG.Disj (g : LG) (a : BitVec 64) (i : Nat) : Prop :=
  ∀ j, j < 16 * g.N → a + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j

structure Layout (g : LG) (m0 : Memory) : Prop where
  keyLen : g.key.length = 24
  sched : KeySchedOk g.key g.ks
  xLen : g.x.length = 16 * g.N
  bound : 16 * g.N ≤ 2 ^ 36
  hsigned : g.inp.toInt + 16 * g.N ≤ 2 ^ 63
  c0_iv : leBytes 16 g.c0 = g.ivb
  inR : Readable m0 g.inp g.x
  outW : Wr m0 g.out (16 * g.N)
  outR : ∀ j, j < 16 * g.N → (m0.perm (g.out + BitVec.ofNat 64 j)).r = true
  /-- in place or separate buffers -/
  sep : ∀ i j, i < 16 * g.N → j < 16 * g.N →
    g.inp + BitVec.ofNat 64 i = g.out + BitVec.ofNat 64 j → i = j
  keyR : Rd m0 g.keyP 208
  keys : KeysOk g.key (fun j => m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j)))
  keyD : ∀ i, i < 208 → g.Disj g.keyP i
  tabR : RdT m0 g.xiP
  tab : TabOk g.H (fun o => m0.read128 (g.xiP + BitVec.ofNat 64 o))
  tabD : ∀ i, 32 ≤ i → i < 224 → g.Disj g.xiP i
  cR : Rd m0 g.cP 8
  cVal : m0.read64 g.cP = AesGcmGh.c64
  cD : ∀ i, i < 8 → g.Disj g.cP i

/-- Memory after the first `k` output blocks have been written. -/
structure MemAt (g : LG) (m0 m : Memory) (k : Nat) : Prop where
  frame : ∀ a, (∀ j, j < 16 * k → a ≠ g.out + BitVec.ofNat 64 j) → m.cells a = m0.cells a
  mono : Mono m0 m
  perm : ∀ a, m.perm a = m0.perm a
  written : Readable m g.out (g.y.take (16 * k))
  /-- stores only: `isAnon` kept, `lazyFree` never set -/
  wok : WOk m0 m

structure At (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (off k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + off)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  x3 : g.r0 3#5 = g.xiP
  x5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  x8 : g.r0 8#5 = g.keyP
  x10 : g.r0 10#5 = g.cP
  ge8 : 8 ≤ k
  /-- counter blocks of message blocks `k … k+4` -/
  ctr : ∀ j, j < 5 → s.vregs.regs (BitVec.ofNat 5 j) = ctrBlk g.c0 (k + j)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 5)
  v31 : s.vregs.regs 31#5 = oneTop
  /-- input blocks `k-8 … k-1`, not yet hashed -/
  ct : ∀ j, j < 8 → leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (8 + j))) =
    (g.x.drop (16 * (k - 8 + j))).take 16
  /-- GHASH of the first `k-8` input blocks -/
  v19 : s.vregs.regs 19#5 = g.acc (k - 8)
  mem : MemAt g m0 s.mem k

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Loop
/-! # The main loop of the 192-bit decrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The state at `+0xbe0`, the entry of the tail. -/
structure AtTail (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3440)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  /-- GHASH of all `k` output blocks written so far -/
  v19 : s.vregs.regs 19#5 = g.acc k
  /-- `v0`–`v7`: blocks `k … k+7` up to the last `AESE`; the output block is
  `input ^^^ v ^^^ K 10` -/
  keystream : ∀ j, j < 8 → ∀ p : BitVec 128, k + j < g.N →
    leBytes 16 (p ^^^ (s.vregs.regs (BitVec.ofNat 5 j) ^^^
      m0.read128 (g.keyP + BitVec.ofNat 64 192))) =
      gctr g.key (incN (k + j) (blockOfBytes g.ivb)) (leBytes 16 p)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 8)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k
  /-- the segment's entry state, for the registers not listed here (`TailRegs`) -/
  prev : ∃ e, At pl ex g m0 2308 k e ∧ s.vregs = (runI iTail e).vregs

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Iface
/-! # Interfaces of the dec-192 proof (q500; mirrors q499's enc-128 interface)

The run of `unroll8_eor3_aes_gcm_dec_192_kernel` on `N ≥ 1` blocks is cut into
* `prologue_run`: `+0x8 … +0x2c` (frame push, `x9 = len`, `x16 = ivec`, `x8 = key`, the
  modulo constant `0xc2 << 56` stored at `sp + 0x40`);
* `front_run`: `+0x2c` to the loop entry `+0x390` (`At 1048 8`), the prepretail `+0x7f8`
  (`At 2308 8`), or, for `N ≤ 8`, the tail `+0xbe0` (`TailIn 0`);
* the main loop (`Loop.lean`, `loop_to_tail`), then `tailIn_of_atTail`;
* `tail_run`: from `TailIn k` (`1 ≤ N - k ≤ 8`) to `AtEnd` at `+0xf28` (the epilogue; in the decrypt kernel `+0xf20` stores `ivec` and `+0xf24` sets `x0`);
* the epilogue and the contract (`Main.lean`).

`LG.r0` are the general registers at the loop (only `x0`, `x2` change between `+0x390` and
`+0xf28` apart from the scratch registers of the tail); `REnv` says what they hold. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

/-- The general registers at the loop (`g.r0`), relative to the registers `R` after the prologue. -/
structure REnv (g : LG) (ivP : BitVec 64) (R : BitVec 5 → BitVec 64) : Prop where
  r1 : g.r0 1#5 = BitVec.ofNat 64 (128 * g.N)
  r3 : g.r0 3#5 = g.xiP
  r4 : g.r0 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  r8 : g.r0 8#5 = g.keyP
  r9 : g.r0 9#5 = BitVec.ofNat 64 (16 * g.N)
  r10 : g.r0 10#5 = g.cP
  r16 : g.r0 16#5 = ivP
  /-- `x19 … x30` (and `x31`) as after the prologue -/
  hi : ∀ r : BitVec 5, 19 ≤ r.toNat → g.r0 r = R r

/-- Memory facts beyond `Layout` that the end of the run needs: `Xi` and `ivec` writable, disjoint
from the output and from each other. -/
structure MEnv (g : LG) (m0 : Memory) (ivP : BitVec 64) : Prop where
  N1 : 1 ≤ g.N
  xiW : Wr m0 g.xiP 16
  xiR : Rd m0 g.xiP 16
  ivW : Wr m0 ivP 16
  ivR : Rd m0 ivP 16
  xiD : ∀ i, i < 16 → g.Disj g.xiP i
  ivD : ∀ i, i < 16 → g.Disj ivP i
  xiv : ∀ i j, i < 16 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  /-- `ivec` is disjoint from the table entry `H` and from the reduction constant (the 192 kernel
  stores `ivec` before it reads them) -/
  ivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  ivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  /-- the counter register is the `ivec` block -/
  c0 : g.c0 = m0.read128 ivP

/-- The state at `+0xbe0`, the entry of the tail, with `k` blocks done: `AtTail` with the round
key 10 in `v26` in place of the link to the loop. -/
structure TailIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3440)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  /-- GHASH of the first `k` input blocks -/
  v19 : s.vregs.regs 19#5 = g.acc k
  /-- `v0`–`v7`: blocks `k … k+7` up to the last `AESE`; the output block is
  `input ^^^ v ^^^ K 12` -/
  keystream : ∀ j, j < 8 → ∀ p : BitVec 128, k + j < g.N →
    leBytes 16 (p ^^^ (s.vregs.regs (BitVec.ofNat 5 j) ^^^
      m0.read128 (g.keyP + BitVec.ofNat 64 192))) =
      gctr g.key (incN (k + j) (blockOfBytes g.ivb)) (leBytes 16 p)
  v26 : s.vregs.regs 26#5 = m0.read128 (g.keyP + BitVec.ofNat 64 192)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 8)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k

/-- The state at `+0xf28` (the epilogue): everything written, `x0 = |x|`. -/
structure AtEnd (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (ivP : BitVec 64) (R : BitVec 5 → BitVec 64) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 4280)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N)
  hi : ∀ r : BitVec 5, 19 ≤ r.toNat → s.regs.regs r = R r
  /-- only output, `Xi` and `ivec` bytes changed -/
  frame : ∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
    (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ ivP + BitVec.ofNat 64 j) →
    s.mem.cells a = m0.cells a
  perm : ∀ a, s.mem.perm a = m0.perm a
  wok : WOk m0 s.mem
  out : Readable s.mem g.out g.y
  xi : Readable s.mem g.xiP (bytesOfBlock (g.acc g.N))
  iv : Readable s.mem ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb)))

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The state after the prologue (`+0x2c`), from the state `s` at `+0x8`. -/
structure AtPro (pl : Placement) (ex : String → Option (State → State)) (s t : State) : Prop where
  pc : t.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)
  run : t.status = .Running
  code : (P pl ex).CodeLoaded t.mem
  sp : t.sp = s.sp - 80#64
  al : t.spAligned = true
  regs : t.regs.regs = upd (upd (upd (upd s.regs.regs 9#5 (s.regs.regs 1#5 >>> 3)) 16#5
    (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)) 5#5 0xc200000000000000#64
  vregs : t.vregs.regs = s.vregs.regs
  /-- only the 80 bytes below `sp` changed -/
  frame : ∀ a, (∀ j, j < 80 → a ≠ s.sp - 80#64 + BitVec.ofNat 64 j) → t.mem.cells a = s.mem.cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  wok : WOk s.mem t.mem
  /-- the saved `d8 … d15` (`sp - 80 + 8 j`) and the modulo constant at `sp - 80 + 64` -/
  saved : ∀ j, j < 8 → t.mem.read64 (s.sp - 80#64 + BitVec.ofNat 64 (8 * j)) =
    (s.vregs.regs (BitVec.ofNat 5 (8 + j))).truncate 64
  cst : t.mem.read64 (s.sp - 80#64 + 64#64) = AesGcmGh.c64
  zero : t.mem.read64 (s.sp - 80#64 + 72#64) = 0#64

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.FrontHead
/-! # The head `+0x2c … +0x31c` of the dec-192 kernel in mathematical form (q500, `Front`)

Blocks `0 … 7` up to the last `AESE` (counters `ivec + j`), `v19` the byte-reversed `Xi`, the counter
`v30`, the increment `v31`, the round key 12 in `v26`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- `v31` as the head builds it. -/
def hone : BitVec 128 :=
  setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))

/-- The head's counter register advanced `n` times. -/
def hctrN (s : State) : Nat → BitVec 128
  | 0 => rev32s (s.mem.read128 (s.regs.regs 16#5))
  | n + 1 => add4s (hctrN s n) hone

/-- The counter block of block `j` in the head. -/
def hcb (s : State) (j : Nat) : BitVec 128 :=
  if j = 0 then s.mem.read128 (s.regs.regs 16#5) else rev32s (hctrN s j)

/-! ## The head's values as counters, keystream and `Xi` -/

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.LoadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wLoad : List (BitVec 32) := [2898338824#32, 2898340874#32, 2898342924#32, 3456198945#32, 3456133376#32, 2894136384#32, 1847593920#32, 1321175006#32, 1847593921#32, 1321175006#32, 3456330083#32, 3456264514#32, 2894138434#32, 2898344974#32, 1847593922#32, 1321175006#32, 3456395652#32, 1847593923#32, 1321175006#32, 3456461221#32, 2894140484#32, 3942973471#32, 3456526790#32, 3456592359#32, 1847593924#32, 1321175006#32, 2894142534#32]
def iLoad : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1a#5 0x09#5 0x01#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1a#5 0x08#5 0x00#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x00#5 0x01#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1a#5 0x0b#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1a#5 0x0a#5 0x02#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x02#5 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1a#5 0x0c#5 0x04#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1a#5 0x0d#5 0x05#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x04#5 0x05#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1a#5 0x0e#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1a#5 0x0f#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x06#5 0x07#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.LoadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Load`
(function offsets 0x3a8 to 0x414) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.LoadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iLoad T.init).getD T.init

end AesGcmKdw192.LoadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.FrontLoad
/-! # The load segment `+0x320 … +0x38c` of the dec-192 kernel in mathematical form (q500)

The first eight input blocks loaded into `v8`–`v15` and the eight output blocks written; blocks
`6`, `7` are loaded after the first four stores, so the facts take as hypothesis `hR` that those
reads see the entry memory (`W4` is the memory after the first four stores). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- Output block `j` of the load segment. -/
def lct (s : State) (j : Nat) : BitVec 128 :=
  pt s j ^^^ s.vregs.regs (BitVec.ofNat 5 j) ^^^ s.vregs.regs 26#5

/-- The memory after the first four stores. -/
def W4 (s : State) : Memory :=
  Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 26#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 26#5))) ((s.regs.regs 2#5) + 0x0000000000000020#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 0x0000000000000020#64)) ^^^ (s.vregs.regs 2#5) ^^^ (s.vregs.regs 26#5))) (((s.regs.regs 2#5) + 0x0000000000000020#64) + 16#64) ((Memory.read128 s.mem (((s.regs.regs 0#5) + 0x0000000000000020#64) + 16#64)) ^^^ (s.vregs.regs 3#5) ^^^ (s.vregs.regs 26#5))

/-- The reads of blocks `6`, `7` see the entry memory. -/
def LoadR (s : State) : Prop :=
  ∀ j, 6 ≤ j → j < 8 → (W4 s).read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * j)) = pt s j

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Front
/-! # The front of the dec-192 kernel: `+0x2c` to the loop, the prepretail or the tail (q500)

`Head` (`+0x2c … +0x31c`), the branch at `+0x31c` (to the tail `+0xbe0` when `N ≤ 8`), `Load`
(`+0x320 … +0x38c`) and the branch at `+0x38c` (to the prepretail `+0x7f8` when `B = 1`).
`FrontH` collects what the head establishes; `tailIn_of` and `at_of_load` build the targets. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- The round keys in `m0`. -/
def kf (g : LG) (m0 : Memory) (j : Nat) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j))

/-- The state after the head (registers, vector registers, memory, `sp`). -/
structure FrontH (g : LG) (m0 : Memory) (u : State) : Prop where
  x0 : u.regs.regs 0#5 = g.inp
  x2 : u.regs.regs 2#5 = g.out
  xr : ∀ r, u.regs.regs r = g.r0 r
  r3 : g.r0 3#5 = g.xiP
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  r8 : g.r0 8#5 = g.keyP
  r10 : g.r0 10#5 = g.cP
  mem : u.mem = m0
  sp : u.sp = g.sp0
  al : u.spAligned = true
  ks : ∀ j, j < 8 → u.vregs.regs (BitVec.ofNat 5 j) =
    aese (kf g m0 11) (wst (kf g m0) (ctrBlk g.c0 j) 11)
  v26 : u.vregs.regs 26#5 = kf g m0 12
  v30 : u.vregs.regs 30#5 = rawCtr g.c0 8
  v31 : u.vregs.regs 31#5 = oneTop
  v19 : u.vregs.regs 19#5 = g.acc 0

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.FrontPro
/-! # The prologue `+0x8 … +0x2c` of the dec-192 kernel (q500, `prologue_run`)

Ported from the encrypt disproof's `K128/Prologue.lean` (same eight instructions and the `stp x5,
xzr`); the memory is tracked as pairs of 64-bit stores `fpw` below `sp`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

/-- Two 64-bit stores at `b + o` and `b + o + 8` (one `stp`). -/
def fpw (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) : Memory :=
  (m.write64 (b + BitVec.ofNat 64 o) x).write64 (b + BitVec.ofNat 64 (o + 8)) y

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.GlueLayout
/-! # `Layout`, `MEnv` and the tail's three extra facts from a memory in `Shape` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

/-- The facts the run needs of the memory `m0` after the prologue. -/
structure GFacts (g : LG) (m0 : Memory) (ivP fr : BitVec 64) : Prop where
  L : Layout g m0
  M : MEnv g m0 ivP
  hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  houtR : Rd m0 g.out (16 * g.N)
  xi : Readable m0 g.xiP g.xi
  frO : ∀ i j, i < 80 → j < 16 * g.N → fr + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j
  frX : ∀ i j, i < 80 → j < 16 → fr + BitVec.ofNat 64 i ≠ g.xiP + BitVec.ofNat 64 j
  frI : ∀ i j, i < 80 → j < 16 → fr + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage1 : List (BitVec 32) := [1310722344#32, 1846036242#32, 1848646920#32, 1324998929#32, 1846035739#32, 1019282441#32, 251257107#32, 774381435#32, 1285517388#32, 3456202028#32, 250798962#32, 251716624#32]
def iStage1 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage1`
(function offsets 0xe60 to 0xe90) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iStage1 T.init).getD T.init

end AesGcmKdw192.Stage1Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage2 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1019282441#32, 1846035739#32, 774381435#32, 251716624#32, 1324867868#32, 1285517388#32, 3456267564#32, 1849433649#32, 251192187#32, 251126042#32, 1849368146#32, 1849302643#32]
def iStage2 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage2`
(function offsets 0xe90 to 0xec8) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iStage2 T.init).getD T.init

end AesGcmKdw192.Stage2Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage3 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1846035739#32, 774381435#32, 1847068539#32, 1324802332#32, 1019282441#32, 1849433649#32, 251060506#32, 1324737403#32, 1849302643#32, 251716624#32, 1285517388#32, 1849368146#32, 3456333100#32]
def iStage3 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x0c#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage3`
(function offsets 0xec8 to 0xf04) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iStage3 T.init).getD T.init

end AesGcmKdw192.Stage3Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage4 : List (BitVec 32) := [1310722344#32, 1848646920#32, 251716624#32, 1019282441#32, 1846035739#32, 250929434#32, 774381435#32, 1849302643#32, 250995579#32, 1285517388#32, 1324671260#32, 3456398636#32, 1849368146#32, 1849433649#32]
def iStage4 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage4`
(function offsets 0xf04 to 0xf3c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage4Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iStage4 T.init).getD T.init

end AesGcmKdw192.Stage4Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage5 : List (BitVec 32) := [1036000377#32, 1847149369#32, 1310722344#32, 1019282441#32, 1848646920#32, 1846035739#32, 1324998940#32, 1849433649#32, 251716624#32, 251257114#32, 1285517388#32, 774381435#32, 3456464172#32, 1849302643#32, 1035999352#32, 1847068539#32, 1324934011#32, 1849368146#32]
def iStage5 : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage5`
(function offsets 0xf3c to 0xf84) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iStage5 T.init).getD T.init

end AesGcmKdw192.Stage5Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage6 : List (BitVec 32) := [1310722344#32, 1035998327#32, 1847018231#32, 1848646920#32, 1846035739#32, 1019282441#32, 1324867868#32, 774381435#32, 1849433649#32, 251126042#32, 251192187#32, 251716624#32, 1849302643#32, 1285517388#32, 1849368146#32, 3456529708#32]
def iStage6 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x0c#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage6`
(function offsets 0xf84 to 0xfc4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iStage6 T.init).getD T.init

end AesGcmKdw192.Stage6Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage7 : List (BitVec 32) := [1310722344#32, 1019282441#32, 1035997302#32, 1846952662#32, 1848646920#32, 251716624#32, 1035996277#32, 251060506#32, 1846035739#32, 1285517388#32, 1324802332#32, 3456595244#32, 774381435#32, 1847068539#32, 1324737403#32, 1849302643#32, 1849368146#32, 1849433649#32]
def iStage7 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.Stage7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage7`
(function offsets 0xfc4 to 0x100c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage7Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iStage7 T.init).getD T.init

end AesGcmKdw192.Stage7Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.TStartChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wTStart : List (BitVec 32) := [3405774981#32, 2906936436#32, 1846821524#32, 1019282441#32, 2907071608#32, 1847149369#32, 1320820573#32, 2907004022#32, 1846952662#32, 1847018231#32, 1846755952#32, 3456136492#32, 4043423935#32]
def iTStart : List Instr :=
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1a#5 0x03#5 0x1a#5 0x1d#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false) :: []

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.TStartRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `TStart`
(function offsets 0xd70 to 0xda4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.TStartSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

def sym : T.SSt := (T.run iTStart T.init).getD T.init

end AesGcmKdw192.TStartSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.TRunDefs
/-! # The tail of the dec-192 kernel (`+0xbe0 … +0xf28`): definitions and generic lemmas

`KS g m0 v b`: register `v` is the keystream of block `b` up to the last `EOR` with round key 10.
The GHASH of the tail: the blocks `k … N-1` (the first absorbing `acc k`) are multiplied by
`H^r … H^1`; `aL/aH/aM H n cs` are the three accumulators of a prefix `cs` of the entries when `n`
blocks remain after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

/-- Round key 10 in the base memory. -/
def K12 (g : LG) (m0 : Memory) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 192)

/-- `v` is the keystream register of block `b` (before the `EOR` with round key 10). -/
def KS (g : LG) (m0 : Memory) (v : BitVec 128) (b : Nat) : Prop :=
  ∀ p : BitVec 128, leBytes 16 (p ^^^ (v ^^^ K12 g m0)) =
    gctr g.key (incN b (blockOfBytes g.ivb)) (leBytes 16 p)

/-- Input block `j` (bytes). -/
def inB (g : LG) (j : Nat) : List (BitVec 8) := (g.x.drop (16 * j)).take 16
/-- Output block `j` (bytes). -/
def outB (g : LG) (j : Nat) : List (BitVec 8) := (g.y.drop (16 * j)).take 16
/-- Input block `j` as a GCM block. -/
def xb (g : LG) (j : Nat) : BitVec 128 := blockOfBytes (inB g j)

/-- The entry `i` of the tail's GHASH from block `k`. -/
def ent (g : LG) (k i : Nat) : BitVec 128 := if i = 0 then g.acc k ^^^ xb g k else xb g (k + i)
/-- The first `n` entries. -/
def ents (g : LG) (k n : Nat) : List (BitVec 128) := (List.range n).map (ent g k)

/-- The twisted power `H^n` as in the table. -/
def pw (H : BitVec 128) (n : Nat) : BitVec 128 := twist (hpow H n)

def aL (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (pw H (n + cs.length + 1))) ^^^ aL H n cs
def aH (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (pw H (n + cs.length + 1))) ^^^ aH H n cs
def aM (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c) (lo (pw H (n + cs.length + 1)) ^^^ hi (pw H (n + cs.length + 1))) ^^^
      aM H n cs

/-! ## GHASH over `r` blocks -/

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K192.TRunInv
/-! # The tail of the dec-192 kernel: invariants at the cascade and at the stages

`CIn k c s`: at the cascade segment `Casc c` (`c = 1 … 7`), `r = N - k ≤ 8 - c` blocks left,
the first block's input and output in `v9`/`v12`, `c - 1` keystream shifts done.
`SIn k i b s`: at stage `i` (`i = 1 … 7`; `8` is `Fin` at `+0xe7c`), block `b = N - 9 + i` loaded
in `v9` with its output in `v12` (not stored), the blocks `k … b-1` hashed into `v17`/`v19`/`v18`
with the powers `H^(N-k) … H^(N-b+1)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

/-- Text offsets of the stages (`8`: `Fin`). -/
def stOff : Nat → Nat
  | 1 => 47712
  | 2 => 47760
  | 3 => 47816
  | 4 => 47876
  | 5 => 47932
  | 6 => 48004
  | 7 => 48068
  | _ => 48140

/-- Text offsets of the cascade segments. -/
def cOff : Nat → Nat
  | 1 => 47528
  | 2 => 47576
  | 3 => 47608
  | 4 => 47636
  | 5 => 47660
  | 6 => 47684
  | _ => 47700

/-- The table registers stage `i` and the later ones use without loading them. -/
structure TabR (H : BitVec 128) (i : Nat) (s : State) : Prop where
  t8 : i ≤ 1 → s.vregs.regs 25#5 = ext8 (pw H 8) (pw H 8)
  t78 : i ≤ 2 → s.vregs.regs 24#5 = kara (pw H 8) ++ kara (pw H 7)
  t7 : i ≤ 2 → s.vregs.regs 23#5 = ext8 (pw H 7) (pw H 7)
  t6 : i ≤ 3 → s.vregs.regs 22#5 = ext8 (pw H 6) (pw H 6)
  t56 : i ≤ 4 → s.vregs.regs 21#5 = kara (pw H 6) ++ kara (pw H 5)
  t5 : i ≤ 4 → s.vregs.regs 20#5 = ext8 (pw H 5) (pw H 5)
  t34 : i = 6 → s.vregs.regs 24#5 = kara (pw H 4) ++ kara (pw H 3)
  t12 : i = 8 → s.vregs.regs 21#5 = kara (pw H 2) ++ kara (pw H 1)

structure SIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k i b : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (stOff i)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  hb : b + 9 = g.N + i
  hkb : k ≤ b
  hk8 : g.N ≤ k + 8
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (b + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * b)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → s.regs.regs r = g.r0 r
  v9 : leBytes 16 (s.vregs.regs 9#5) = inB g b
  v12 : leBytes 16 (s.vregs.regs 12#5) = outB g b
  v16 : s.vregs.regs 16#5 = if b = k then swap64 (g.acc k) else 0
  v29 : s.vregs.regs 29#5 = K12 g m0
  ks : ∀ j, i ≤ j → j < 8 → KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (b + 1 + (j - i))
  a17 : 2 ≤ i → s.vregs.regs 17#5 = aL g.H (9 - i) (ents g k (b - k))
  a19 : 2 ≤ i → s.vregs.regs 19#5 = aH g.H (9 - i) (ents g k (b - k))
  a18 : 2 ≤ i → s.vregs.regs 18#5 = aM g.H (9 - i) (ents g k (b - k))
  tab : TabR g.H i s
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 g.N
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem b

structure CIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k c : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (cOff c)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  hr : g.N + c ≤ k + 8
  hk : k < g.N
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  x5 : s.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k))
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → s.regs.regs r = g.r0 r
  v9 : leBytes 16 (s.vregs.regs 9#5) = inB g k
  v12 : leBytes 16 (s.vregs.regs 12#5) = outB g k
  v16 : s.vregs.regs 16#5 = swap64 (g.acc k)
  v29 : s.vregs.regs 29#5 = K12 g m0
  ks1 : k + 1 < g.N → KS g m0 (s.vregs.regs 1#5) (k + 1)
  ks : ∀ j, c ≤ j → j < 8 → k + j + 1 < g.N + c →
    KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + j + 1 - c)
  z : 2 ≤ c → s.vregs.regs 17#5 = 0 ∧ s.vregs.regs 18#5 = 0 ∧ s.vregs.regs 19#5 = 0
  t8 : s.vregs.regs 25#5 = ext8 (pw g.H 8) (pw g.H 8)
  t7 : s.vregs.regs 23#5 = ext8 (pw g.H 7) (pw g.H 7)
  t6 : s.vregs.regs 22#5 = ext8 (pw g.H 6) (pw g.H 6)
  t5 : s.vregs.regs 20#5 = ext8 (pw g.H 5) (pw g.H 5)
  t56 : s.vregs.regs 21#5 = kara (pw g.H 6) ++ kara (pw g.H 5)
  t24 : s.vregs.regs 24#5 =
    if c ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7) else kara (pw g.H 4) ++ kara (pw g.H 3)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 9 - c)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def iBody : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x19#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1c#5 0x0a#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1c#5 0x09#5 0x01#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1c#5 0x0d#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1c#5 0x08#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x00#5 0x01#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x03#5 0x14#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1c#5 0x0c#5 0x04#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x11#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1c#5 0x0b#5 0x03#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x02#5 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x03#5 0x17#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x03#5 0x16#5 0x01#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x04#5 0x05#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1c#5 0x0f#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1c#5 0x0e#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x06#5 0x07#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.BodyRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Body`
(function offsets 0x498 to 0xa04) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.BodySeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw256

def sym : SSt := (run iBody init).getD init

end AesGcmKdw256.BodySeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.BodyMath
/-! # The main loop body of the 256-bit decrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's input ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- Round key `i`. -/
def rk (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * i))
/-- The state after `j` full rounds. -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => rnd (K j) (wst K p j)
/-- AES-128 as the kernel computes it. -/
def aes14 (K : Nat → BitVec 128) (p : BitVec 128) : BitVec 128 := aese (K 13) (wst K p 13) ^^^ K 14
/-- `v30` advanced `n` times by `v31`. -/
def ctrN (s : State) : Nat → BitVec 128
  | 0 => s.vregs.regs 30#5
  | n + 1 => add4s (ctrN s n) (s.vregs.regs 31#5)
/-- The counter block built from `ctrN s n`. -/
def ctr (s : State) (n : Nat) : BitVec 128 := rev32s (ctrN s n)
/-- Input block `i`. -/
def pt (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * i))
/-- The counter block used for block `i` of this iteration. -/
def cb (s : State) (i : Nat) : BitVec 128 :=
  if i < 5 then s.vregs.regs (BitVec.ofNat 5 i) else ctr s (i - 5)
/-- Output block `i`. -/
def ct (s : State) (i : Nat) : BitVec 128 := pt s i ^^^ aes14 (rk s) (cb s i)

/-- `n` blocks written one after the other at `a`. -/
def writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) : Nat → Memory
  | 0 => m
  | n + 1 => (writeBlocks m a f n).write128 (a + BitVec.ofNat 64 (16 * n)) (f n)

/-! ## GHASH -/

def swap64 (v : BitVec 128) : BitVec 128 := lo v ++ hi v
/-- `Σ lo c ⊗ lo t` over pairs (block, table entry). -/
def accL : List (BitVec 128 × BitVec 128) → BitVec 128
  | [] => 0
  | p :: ps => pm (lo p.1) (lo p.2) ^^^ accL ps
def accH : List (BitVec 128 × BitVec 128) → BitVec 128
  | [] => 0
  | p :: ps => pm (hi p.1) (hi p.2) ^^^ accH ps
/-- The Karatsuba middle sum over pairs (block, middle table half). -/
def accM : List (BitVec 128 × BitVec 64) → BitVec 128
  | [] => 0
  | p :: ps => pm (lo p.1 ^^^ hi p.1) p.2 ^^^ accM ps
/-- The reduction (`AesGcmKdec.red8` for `k = 0xc2 << 56`). -/
def red8 (k : BitVec 64) (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) k ^^^ swap64 L
  H ^^^ pm (lo b) k ^^^ swap64 b

/-- The table entry at offset `o` from `x3`. -/
def tab (s : State) (o : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o)
/-- The block held by `v(8+j)`. -/
def blk (s : State) (j : Nat) : BitVec 128 := swap64 (AesGcmAllFw.rev64 (s.vregs.regs (BitVec.ofNat 5 (8 + j))))
/-- The eight blocks, the first one absorbing the accumulator `v19`. -/
def blk' (s : State) (j : Nat) : BitVec 128 := if j = 0 then s.vregs.regs 19#5 ^^^ blk s 0 else blk s j
def powOff : List Nat := [208, 176, 160, 128, 112, 80, 64, 32]
def pows (s : State) : List (BitVec 128 × BitVec 128) :=
  powOff.zipIdx.map fun p => (blk' s p.2, tab s p.1)
def mids (s : State) : List (BitVec 128 × BitVec 64) :=
  [(blk' s 0, hi (tab s 192)), (blk' s 1, lo (tab s 192)), (blk' s 2, hi (tab s 144)),
   (blk' s 3, lo (tab s 144)), (blk' s 4, hi (tab s 96)), (blk' s 5, lo (tab s 96)),
   (blk' s 6, hi (tab s 48)), (blk' s 7, lo (tab s 48))]
/-- The reduction constant loaded from `x10`. -/
def redc (s : State) : BitVec 64 := lo (s.mem.readSimdSized .D64 (s.regs.regs 10#5))

/-- The first block as the kernel holds it. -/
def x0 (s : State) : BitVec 128 :=
  AesGcmAllFw.rev64 (s.vregs.regs 8#5) ^^^ ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)
def kL (s : State) : BitVec 128 :=
  pmull2 (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kH (s : State) : BitVec 128 :=
  pmull (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kM (s : State) : BitVec 128 :=
  pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) (tab s 48) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) (tab s 48)

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc1 : List (BitVec 32) := [1319509191#32, 1858045918#32, 1319443622#32, 1319378053#32, 1319312484#32, 251716627#32, 251716625#32, 251716626#32, 1319246915#32, 4043407551#32, 1319181346#32]
def iCasc1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x13#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x11#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x03#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x060#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x02#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc1`
(function offsets 0xf30 to 0xf5c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iCasc1 T.init).getD T.init

end AesGcmKdw256.Casc1Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc2 : List (BitVec 32) := [1319509191#32, 1319443622#32, 1319378053#32, 4043391167#32, 1858045918#32, 1319312484#32, 1319181347#32]
def iCasc2 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x050#12 false) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x03#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc2`
(function offsets 0xf60 to 0xf7c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iCasc2 T.init).getD T.init

end AesGcmKdw256.Casc2Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc3 : List (BitVec 32) := [4043374783#32, 1319509191#32, 1858045918#32, 1319443622#32, 1319378053#32, 1319181348#32]
def iCasc3 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x040#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x04#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc3`
(function offsets 0xf80 to 0xf98) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iCasc3 T.init).getD T.init

end AesGcmKdw256.Casc3Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc4 : List (BitVec 32) := [1858045918#32, 1319509191#32, 4043358399#32, 1319443622#32, 1319181349#32]
def iCasc4 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x030#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x05#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc4`
(function offsets 0xf9c to 0xfb0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc4Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iCasc4 T.init).getD T.init

end AesGcmKdw256.Casc4Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc5 : List (BitVec 32) := [1035999352#32, 1858045918#32, 1319509191#32, 4043342015#32, 1319181350#32]
def iCasc5 : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x06#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc5`
(function offsets 0xfb4 to 0xfc8) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iCasc5 T.init).getD T.init

end AesGcmKdw256.Casc5Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc6 : List (BitVec 32) := [1858045918#32, 1319181351#32, 4043325631#32]
def iCasc6 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x07#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x010#12 false) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc6`
(function offsets 0xfcc to 0xfd8) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iCasc6 T.init).getD T.init

end AesGcmKdw256.Casc6Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wCasc7 : List (BitVec 32) := [1858045918#32, 1035996277#32]
def iCasc7 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Casc7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc7`
(function offsets 0xfdc to 0xfe4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc7Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iCasc7 T.init).getD T.init

end AesGcmKdw256.Casc7Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Ends
/-! # The ends of the 256-bit decrypt kernel: the entry branch 0x0..0x8 and 0x1248..`ret`.
0x8..0x2c (`iPro`) has decode and `Good` facts only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wPro : List (BitVec 32) := [1840981992#32, 3544448041#32, 2852389872#32, 2852455400#32, 1828794346#32, 1828861932#32, 1828929518#32, 3539484677#32]
def iPro : List Instr :=
  (.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64)) ::
  (.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0xc200#16 48) :: []

def wEpi : List (BitVec 32) := [1832988650#32, 1833056236#32, 1833123822#32, 1824860136#32]
def iEpi : List Instr :=
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) ::
  (.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64)) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wFin : List (BitVec 32) := [1279291482#32, 2856256486#32, 2453674017#32, 3506569249#32, 1847593950#32, 1031799326#32, 3405841377#32, 2453674017#32, 2596349126#32, 4043374655#32, 2856256487#32, 2594156750#32, 2592518381#32, 1309154720#32, 1310203328#32, 1310727465#32, 1035995252#32, 1846821524#32, 1860181836#32, 1310722344#32, 1848646920#32, 1846035728#32, 1324671260#32, 774381072#32, 250929434#32, 1849433649#32, 250995216#32, 1848647250#32, 4248830288#32, 1849302643#32, 250667573#32, 1848843822#32, 1846624817#32, 1275097164#32, 1848516178#32, 1848974901#32, 1848974930#32, 250667601#32, 1846690386#32, 1848712819#32, 1848778355#32, 1846755955#32, 1310722675#32, 1275097203#32, 2852717536#32]
def iFin : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x11#5 0x0e#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x11#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x11#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.FinRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Fin`
(function offsets 0x1194 to 0x1248) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.FinSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iFin T.init).getD T.init

end AesGcmKdw256.FinSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.HeadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wHead : List (BitVec 32) := [2432762858#32, 1279291904#32, 3535798319#32, 1325458463#32, 1310203391#32, 2852717541#32, 3506439333#32, 1847592990#32, 1321175006#32, 1847593921#32, 1321175006#32, 1847593922#32, 1321175006#32, 2906680602#32, 1847593923#32, 1321175006#32, 1847593924#32, 1321175006#32, 1311263552#32, 1311270912#32, 1847593925#32, 1321175006#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1847593926#32, 1321175006#32, 1847593927#32, 1311263556#32, 1311271044#32, 1311263558#32, 1311271110#32, 1311263557#32, 1311271077#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 2906745116#32, 1311263590#32, 1311271110#32, 1311263588#32, 1311271044#32, 1311263584#32, 1311270912#32, 1311263589#32, 1311271077#32, 1311263591#32, 1311271143#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263587#32, 1311271011#32, 1311263619#32, 1311271011#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1311263617#32, 1311270945#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263620#32, 1311271044#32, 2906812699#32, 1311263553#32, 1311270945#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1311263558#32, 1311271110#32, 1311263591#32, 1311271143#32, 1311263587#32, 1311271011#32, 1311263590#32, 1311271110#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263589#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263622#32, 1311271110#32, 2906877210#32, 1311263620#32, 1311271044#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263617#32, 1311270945#32, 1311263556#32, 1311271044#32, 1311263555#32, 1311271011#32, 1311263559#32, 1311271143#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263557#32, 1311271077#32, 1311263554#32, 1311270978#32, 1311263553#32, 1311270945#32, 2906941724#32, 1311263589#32, 1311271077#32, 1311263584#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263591#32, 1311271143#32, 1311263588#32, 1311271044#32, 1311263585#32, 1311270945#32, 1311263590#32, 1311271110#32, 2457460901#32, 1311263623#32, 1311271143#32, 1311263621#32, 1311271077#32, 1311263616#32, 1311270912#32, 1311263617#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263620#32, 1311271044#32, 1311263619#32, 1311271011#32, 1311263622#32, 1311271110#32, 1311263554#32, 1311270978#32, 1279291507#32, 1846755955#32, 1310722675#32, 2907009307#32, 2336295940#32, 2332033189#32, 1311263555#32, 1311271011#32, 1311263558#32, 1311271110#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 1311263559#32, 1311271143#32, 1311263552#32, 1311270912#32, 1311263553#32, 1311270945#32, 1311263588#32, 1311271044#32, 1311263591#32, 1311271143#32, 1311263589#32, 1311271077#32, 1311263585#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263590#32, 1311271110#32, 1311263587#32, 1311271011#32, 2907073818#32, 1311263616#32, 1311270912#32, 1321175006#32, 1311263623#32, 1311271143#32, 1311263619#32, 1311271011#32, 1311263617#32, 1311270945#32, 1311263621#32, 1311271077#32, 1311263620#32, 1311271044#32, 1311263618#32, 1311270978#32, 1311263622#32, 1311271110#32, 1036007708#32, 1311263553#32, 1311270945#32, 1311263556#32, 1311271044#32, 1311263557#32, 1311271077#32, 3942973471#32, 1311263555#32, 1311271011#32, 1311263554#32, 1311270978#32, 1311263558#32, 1311271110#32, 1311263552#32, 1311270912#32, 1311263559#32, 1311271143#32, 1311263589#32, 1311263585#32, 1311263586#32, 1311263584#32, 1311263588#32, 1311263590#32, 1311263587#32, 1311263591#32]
def iHead : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32) ::
  (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x00#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.HeadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x424) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iHead T.init).getD T.init

end AesGcmKdw256.HeadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TailChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def iTail : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x11#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TailRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Tail`
(function offsets 0xa08 to 0xef8) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.TailSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw256

def sym : SSt := (run iTail init).getD init

end AesGcmKdw256.TailSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes14` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-- The eight bytes of `d` reversed. -/
def byteRev64 (d : BitVec 64) : BitVec 64 :=
  d.extractLsb' 0 8 ++ d.extractLsb' 8 8 ++ d.extractLsb' 16 8 ++ d.extractLsb' 24 8 ++
    d.extractLsb' 32 8 ++ d.extractLsb' 40 8 ++ d.extractLsb' 48 8 ++ d.extractLsb' 56 8

/-! ## The counter -/

/-- `v31`: one in the top lane. -/
def oneTop : BitVec 128 := 1#32 ++ 0#96

/-- The raw counter (`v30` form) of message block `j`, `c0` being the register loaded from `ivec`. -/
def rawCtr (c0 : BitVec 128) (j : Nat) : BitVec 128 :=
  AesGcmKdec.addTop (BitVec.ofNat 32 j) (AesGcmKdec.rev32q c0)
/-- The counter block of message block `j`, as a register. -/
def ctrBlk (c0 : BitVec 128) (j : Nat) : BitVec 128 := rev32s (rawCtr c0 j)

/-! ## The cipher -/

/-- The round keys `K` hold the key schedule of `key`. -/
def KeysOk (key : List (BitVec 8)) (K : Nat → BitVec 128) : Prop :=
  ∀ j, j ≤ 14 → leBytes 16 (K j) = ((expandedKey key).drop (16 * j)).take 16

/-! ## The table -/

/-- The table values the segments read, by offset from `x3 = Xi`. -/
structure TabOk (H : BitVec 128) (T : Nat → BitVec 128) : Prop where
  p1 : T 32 = twist (hpow H 1)
  k12 : T 48 = kara (twist (hpow H 2)) ++ kara (twist (hpow H 1))
  p2 : T 64 = twist (hpow H 2)
  p3 : T 80 = twist (hpow H 3)
  k34 : T 96 = kara (twist (hpow H 4)) ++ kara (twist (hpow H 3))
  p4 : T 112 = twist (hpow H 4)
  p5 : T 128 = twist (hpow H 5)
  k56 : T 144 = kara (twist (hpow H 6)) ++ kara (twist (hpow H 5))
  p6 : T 160 = twist (hpow H 6)
  p7 : T 176 = twist (hpow H 7)
  k78 : T 192 = kara (twist (hpow H 8)) ++ kara (twist (hpow H 7))
  p8 : T 208 = twist (hpow H 8)

/-- The block bytes held by `v(8+j)`, as a GCM block. -/
def gblk (s : State) (j : Nat) : BitVec 128 :=
  blockOfBytes (leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (8 + j))))

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmAllFw

structure WOk (m0 m : Memory) : Prop where
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.LoopInv
/-! # The invariant of the main loop of the 256-bit decrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks decrypted and written, the last eight input blocks still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- Offset of the kernel in the text block. -/
def fnOff : Nat := 53056

structure LG where
  inp : BitVec 64
  out : BitVec 64
  xiP : BitVec 64
  keyP : BitVec 64
  cP : BitVec 64
  /-- number of blocks -/
  N : Nat
  key : List (BitVec 8)
  ks : List (BitVec 8)
  x : List (BitVec 8)
  H : BitVec 128
  xi : List (BitVec 8)
  ivb : List (BitVec 8)
  /-- the register loaded from `ivec` -/
  c0 : BitVec 128
  /-- registers and `sp` at the loop (only `x0`, `x2` change) -/
  r0 : BitVec 5 → BitVec 64
  sp0 : BitVec 64

/-- The output of the whole call. -/
def LG.y (g : LG) : List (BitVec 8) := gctr g.key (blockOfBytes g.ivb) g.x
/-- Number of eight-block batches before the tail. -/
def LG.B (g : LG) : Nat := (g.N - 1) / 8
/-- GHASH after the first `j` input (ciphertext) blocks. -/
def LG.acc (g : LG) (j : Nat) : BitVec 128 :=
  G g.H (blockOfBytes g.xi) ((chunks16 (g.x.take (16 * j))).map blockOfBytes)

/-- The range `[a, a + n)` does not meet the output. -/
def LG.Disj (g : LG) (a : BitVec 64) (i : Nat) : Prop :=
  ∀ j, j < 16 * g.N → a + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j

structure Layout (g : LG) (m0 : Memory) : Prop where
  keyLen : g.key.length = 32
  sched : KeySchedOk g.key g.ks
  xLen : g.x.length = 16 * g.N
  bound : 16 * g.N ≤ 2 ^ 36
  hsigned : g.inp.toInt + 16 * g.N ≤ 2 ^ 63
  c0_iv : leBytes 16 g.c0 = g.ivb
  inR : Readable m0 g.inp g.x
  outW : Wr m0 g.out (16 * g.N)
  outR : ∀ j, j < 16 * g.N → (m0.perm (g.out + BitVec.ofNat 64 j)).r = true
  /-- in place or separate buffers -/
  sep : ∀ i j, i < 16 * g.N → j < 16 * g.N →
    g.inp + BitVec.ofNat 64 i = g.out + BitVec.ofNat 64 j → i = j
  keyR : Rd m0 g.keyP 240
  keys : KeysOk g.key (fun j => m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j)))
  keyD : ∀ i, i < 240 → g.Disj g.keyP i
  tabR : RdT m0 g.xiP
  tab : TabOk g.H (fun o => m0.read128 (g.xiP + BitVec.ofNat 64 o))
  tabD : ∀ i, 32 ≤ i → i < 224 → g.Disj g.xiP i
  cR : Rd m0 g.cP 8
  cVal : m0.read64 g.cP = AesGcmGh.c64
  cD : ∀ i, i < 8 → g.Disj g.cP i

/-- Memory after the first `k` output blocks have been written. -/
structure MemAt (g : LG) (m0 m : Memory) (k : Nat) : Prop where
  frame : ∀ a, (∀ j, j < 16 * k → a ≠ g.out + BitVec.ofNat 64 j) → m.cells a = m0.cells a
  mono : Mono m0 m
  perm : ∀ a, m.perm a = m0.perm a
  written : Readable m g.out (g.y.take (16 * k))
  /-- stores only: `isAnon` kept, `lazyFree` never set -/
  wok : WOk m0 m

structure At (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (off k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + off)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  x3 : g.r0 3#5 = g.xiP
  x5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  x8 : g.r0 8#5 = g.keyP
  x10 : g.r0 10#5 = g.cP
  ge8 : 8 ≤ k
  /-- counter blocks of message blocks `k … k+4` -/
  ctr : ∀ j, j < 5 → s.vregs.regs (BitVec.ofNat 5 j) = ctrBlk g.c0 (k + j)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 5)
  v31 : s.vregs.regs 31#5 = oneTop
  /-- input blocks `k-8 … k-1`, not yet hashed -/
  ct : ∀ j, j < 8 → leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (8 + j))) =
    (g.x.drop (16 * (k - 8 + j))).take 16
  /-- GHASH of the first `k-8` input blocks -/
  v19 : s.vregs.regs 19#5 = g.acc (k - 8)
  mem : MemAt g m0 s.mem k

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Loop
/-! # The main loop of the 256-bit decrypt kernel and the segment after it

`body_step` (one iteration, `+0x498 … +0xa04`), `loop_run` (from `+0x498` to `+0xa08`),
`after_loop` (`+0xa08 … +0xef8`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The state at `+0xef8`, the entry of the tail. -/
structure AtTail (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3832)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  /-- GHASH of all `k` output blocks written so far -/
  v19 : s.vregs.regs 19#5 = g.acc k
  /-- `v0`–`v7`: blocks `k … k+7` up to the last `AESE`; the output block is
  `input ^^^ v ^^^ K 14` -/
  keystream : ∀ j, j < 8 → ∀ p : BitVec 128, k + j < g.N →
    leBytes 16 (p ^^^ (s.vregs.regs (BitVec.ofNat 5 j) ^^^
      m0.read128 (g.keyP + BitVec.ofNat 64 224))) =
      gctr g.key (incN (k + j) (blockOfBytes g.ivb)) (leBytes 16 p)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 8)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k
  /-- the segment's entry state, for the registers not listed here (`TailRegs`) -/
  prev : ∃ e, At pl ex g m0 2568 k e ∧ s.vregs = (runI iTail e).vregs

end

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Iface
/-! # Interfaces of the dec-256 proof (q500; mirrors q499's enc-128 interface)

The run of `unroll8_eor3_aes_gcm_dec_256_kernel` on `N ≥ 1` blocks is cut into
* `prologue_run`: `+0x8 … +0x2c` (frame push, `x9 = len`, `x16 = ivec`, `x8 = key`, the
  modulo constant `0xc2 << 56` stored at `sp + 0x40`);
* `front_run`: `+0x2c` to the loop entry `+0x498` (`At 1176 8`), the prepretail `+0xa08`
  (`At 2568 8`), or, for `N ≤ 8`, the tail `+0xef8` (`TailIn 0`);
* the main loop (`Loop.lean`, `loop_to_tail`), then `tailIn_of_atTail`;
* `tail_run`: from `TailIn k` (`1 ≤ N - k ≤ 8`) to `AtEnd` at `+0x1248` (the epilogue; in the decrypt kernel `+0x11a8` stores `ivec` and `+0x1244` sets `x0`);
* the epilogue and the contract (`Main.lean`).

`LG.r0` are the general registers at the loop (only `x0`, `x2` change between `+0x498` and
`+0x1248` apart from the scratch registers of the tail); `REnv` says what they hold. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- The general registers at the loop (`g.r0`), relative to the registers `R` after the prologue. -/
structure REnv (g : LG) (ivP : BitVec 64) (R : BitVec 5 → BitVec 64) : Prop where
  r1 : g.r0 1#5 = BitVec.ofNat 64 (128 * g.N)
  r3 : g.r0 3#5 = g.xiP
  r4 : g.r0 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  r8 : g.r0 8#5 = g.keyP
  r9 : g.r0 9#5 = BitVec.ofNat 64 (16 * g.N)
  r10 : g.r0 10#5 = g.cP
  r16 : g.r0 16#5 = ivP
  /-- `x19 … x30` (and `x31`) as after the prologue -/
  hi : ∀ r : BitVec 5, 19 ≤ r.toNat → g.r0 r = R r

/-- Memory facts beyond `Layout` that the end of the run needs: `Xi` and `ivec` writable, disjoint
from the output and from each other. -/
structure MEnv (g : LG) (m0 : Memory) (ivP : BitVec 64) : Prop where
  N1 : 1 ≤ g.N
  xiW : Wr m0 g.xiP 16
  xiR : Rd m0 g.xiP 16
  ivW : Wr m0 ivP 16
  ivR : Rd m0 ivP 16
  xiD : ∀ i, i < 16 → g.Disj g.xiP i
  ivD : ∀ i, i < 16 → g.Disj ivP i
  xiv : ∀ i j, i < 16 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  /-- the counter register is the `ivec` block -/
  c0 : g.c0 = m0.read128 ivP

/-- The state at `+0xef8`, the entry of the tail, with `k` blocks done: `AtTail` with the round
key 14 in `v28` in place of the link to the loop. -/
structure TailIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3832)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  /-- GHASH of the first `k` input blocks -/
  v19 : s.vregs.regs 19#5 = g.acc k
  /-- `v0`–`v7`: blocks `k … k+7` up to the last `AESE`; the output block is
  `input ^^^ v ^^^ K 14` -/
  keystream : ∀ j, j < 8 → ∀ p : BitVec 128, k + j < g.N →
    leBytes 16 (p ^^^ (s.vregs.regs (BitVec.ofNat 5 j) ^^^
      m0.read128 (g.keyP + BitVec.ofNat 64 224))) =
      gctr g.key (incN (k + j) (blockOfBytes g.ivb)) (leBytes 16 p)
  v28 : s.vregs.regs 28#5 = m0.read128 (g.keyP + BitVec.ofNat 64 224)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 8)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k

/-- The state at `+0x1248` (the epilogue): everything written, `x0 = |x|`. -/
structure AtEnd (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (ivP : BitVec 64) (R : BitVec 5 → BitVec 64) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 4680)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N)
  hi : ∀ r : BitVec 5, 19 ≤ r.toNat → s.regs.regs r = R r
  /-- only output, `Xi` and `ivec` bytes changed -/
  frame : ∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
    (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ ivP + BitVec.ofNat 64 j) →
    s.mem.cells a = m0.cells a
  perm : ∀ a, s.mem.perm a = m0.perm a
  wok : WOk m0 s.mem
  out : Readable s.mem g.out g.y
  xi : Readable s.mem g.xiP (bytesOfBlock (g.acc g.N))
  iv : Readable s.mem ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb)))

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The state after the prologue (`+0x2c`), from the state `s` at `+0x8`. -/
structure AtPro (pl : Placement) (ex : String → Option (State → State)) (s t : State) : Prop where
  pc : t.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)
  run : t.status = .Running
  code : (P pl ex).CodeLoaded t.mem
  sp : t.sp = s.sp - 80#64
  al : t.spAligned = true
  regs : t.regs.regs = upd (upd (upd (upd s.regs.regs 9#5 (s.regs.regs 1#5 >>> 3)) 16#5
    (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)) 5#5 0xc200000000000000#64
  vregs : t.vregs.regs = s.vregs.regs
  /-- only the 80 bytes below `sp` changed -/
  frame : ∀ a, (∀ j, j < 80 → a ≠ s.sp - 80#64 + BitVec.ofNat 64 j) → t.mem.cells a = s.mem.cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  wok : WOk s.mem t.mem
  /-- the saved `d8 … d15` (`sp - 80 + 8 j`) and the modulo constant at `sp - 80 + 64` -/
  saved : ∀ j, j < 8 → t.mem.read64 (s.sp - 80#64 + BitVec.ofNat 64 (8 * j)) =
    (s.vregs.regs (BitVec.ofNat 5 (8 + j))).truncate 64
  cst : t.mem.read64 (s.sp - 80#64 + 64#64) = AesGcmGh.c64
  zero : t.mem.read64 (s.sp - 80#64 + 72#64) = 0#64

end

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.FrontHead
/-! # The head `+0x2c … +0x424` of the dec-256 kernel in mathematical form (q500, `Front`)

Blocks `0 … 7` up to the last `AESE` (counters `ivec + j`), `v19` the byte-reversed `Xi`, the counter
`v30`, the increment `v31`, the round key 10 in `v27`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- `v31` as the head builds it. -/
def hone : BitVec 128 :=
  setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))

/-- The head's counter register advanced `n` times. -/
def hctrN (s : State) : Nat → BitVec 128
  | 0 => rev32s (s.mem.read128 (s.regs.regs 16#5))
  | n + 1 => add4s (hctrN s n) hone

/-- The counter block of block `j` in the head. -/
def hcb (s : State) (j : Nat) : BitVec 128 :=
  if j = 0 then s.mem.read128 (s.regs.regs 16#5) else rev32s (hctrN s j)

/-! ## The head's values as counters, keystream and `Xi` -/

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.LoadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wLoad : List (BitVec 32) := [2898338824#32, 2898340874#32, 2898342924#32, 2898344974#32, 3942973471#32, 3456200993#32, 3456135424#32, 2894136384#32, 1847593920#32, 1321175006#32, 3456332131#32, 3456463269#32, 3456397700#32, 1847593921#32, 1321175006#32, 3456266562#32, 2894138434#32, 1847593922#32, 1321175006#32, 3456528838#32, 1847593923#32, 1321175006#32, 2894140484#32, 3456594407#32, 2894142534#32, 1847593924#32, 1321175006#32]
def iLoad : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1c#5 0x09#5 0x01#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1c#5 0x08#5 0x00#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x00#5 0x01#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1c#5 0x0b#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1c#5 0x0d#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1c#5 0x0c#5 0x04#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1c#5 0x0a#5 0x02#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x02#5 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1c#5 0x0e#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x04#5 0x05#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1c#5 0x0f#5 0x07#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x06#5 0x07#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.LoadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Load`
(function offsets 0x428 to 0x494) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.LoadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iLoad T.init).getD T.init

end AesGcmKdw256.LoadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.FrontLoad
/-! # The load segment `+0x428 … +0x494` of the dec-256 kernel in mathematical form (q500)

The first eight input blocks loaded into `v8`–`v15` and the eight output blocks written; blocks
are all loaded before the first store in the 256-bit kernel; `hR` (needed by the 128-bit kernel,
which loads blocks `2 … 7` after two stores) is kept so that `Front` is unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- Output block `j` of the load segment. -/
def lct (s : State) (j : Nat) : BitVec 128 :=
  pt s j ^^^ s.vregs.regs (BitVec.ofNat 5 j) ^^^ s.vregs.regs 28#5

/-- The memory after the first two stores. -/
def W2 (s : State) : Memory :=
  Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 28#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 28#5))

/-- The reads of blocks `2 … 7` see the entry memory. -/
def LoadR (s : State) : Prop :=
  ∀ j, 2 ≤ j → j < 8 → (W2 s).read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * j)) = pt s j

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Front
/-! # The front of the dec-256 kernel: `+0x2c` to the loop, the prepretail or the tail (q500)

`Head` (`+0x2c … +0x424`), the branch at `+0x424` (to the tail `+0xef8` when `N ≤ 8`), `Load`
(`+0x428 … +0x494`) and the branch at `+0x494` (to the prepretail `+0xa08` when `B = 1`).
`FrontH` collects what the head establishes; `tailIn_of` and `at_of_load` build the targets. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- The round keys in `m0`. -/
def kf (g : LG) (m0 : Memory) (j : Nat) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j))

/-- The state after the head (registers, vector registers, memory, `sp`). -/
structure FrontH (g : LG) (m0 : Memory) (u : State) : Prop where
  x0 : u.regs.regs 0#5 = g.inp
  x2 : u.regs.regs 2#5 = g.out
  xr : ∀ r, u.regs.regs r = g.r0 r
  r3 : g.r0 3#5 = g.xiP
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  r8 : g.r0 8#5 = g.keyP
  r10 : g.r0 10#5 = g.cP
  mem : u.mem = m0
  sp : u.sp = g.sp0
  al : u.spAligned = true
  ks : ∀ j, j < 8 → u.vregs.regs (BitVec.ofNat 5 j) =
    aese (kf g m0 13) (wst (kf g m0) (ctrBlk g.c0 j) 13)
  v28 : u.vregs.regs 28#5 = kf g m0 14
  v30 : u.vregs.regs 30#5 = rawCtr g.c0 8
  v31 : u.vregs.regs 31#5 = oneTop
  v19 : u.vregs.regs 19#5 = g.acc 0

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.FrontPro
/-! # The prologue `+0x8 … +0x2c` of the dec-256 kernel (q500, `prologue_run`)

Ported from the encrypt disproof's `K128/Prologue.lean` (same eight instructions and the `stp x5,
xzr`); the memory is tracked as pairs of 64-bit stores `fpw` below `sp`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-- Two 64-bit stores at `b + o` and `b + o + 8` (one `stp`). -/
def fpw (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) : Memory :=
  (m.write64 (b + BitVec.ofNat 64 o) x).write64 (b + BitVec.ofNat 64 (o + 8)) y

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.GlueLayout
/-! # `Layout`, `MEnv` and the tail's three extra facts from a memory in `Shape` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-- The facts the run needs of the memory `m0` after the prologue. -/
structure GFacts (g : LG) (m0 : Memory) (ivP fr : BitVec 64) : Prop where
  L : Layout g m0
  M : MEnv g m0 ivP
  hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  houtR : Rd m0 g.out (16 * g.N)
  xi : Readable m0 g.xiP g.xi
  frO : ∀ i j, i < 80 → j < 16 * g.N → fr + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j
  frX : ∀ i j, i < 80 → j < 16 → fr + BitVec.ofNat 64 i ≠ g.xiP + BitVec.ofNat 64 j
  frI : ∀ i j, i < 80 → j < 16 → fr + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage1 : List (BitVec 32) := [1310722344#32, 1019282441#32, 1285517388#32, 1846036242#32, 1848646920#32, 1846035739#32, 3456202028#32, 1324998929#32, 774381435#32, 251716624#32, 251257107#32, 250798962#32]
def iStage1 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage1`
(function offsets 0xfe8 to 0x1018) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Stage1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iStage1 T.init).getD T.init

end AesGcmKdw256.Stage1Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage2 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1019282441#32, 251716624#32, 1846035739#32, 1285517388#32, 1324867868#32, 251126042#32, 3456267564#32, 1849302643#32, 774381435#32, 251192187#32, 1849368146#32, 1849433649#32]
def iStage2 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage2`
(function offsets 0x1018 to 0x1050) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Stage2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iStage2 T.init).getD T.init

end AesGcmKdw256.Stage2Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage3 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1324802332#32, 1846035739#32, 1019282441#32, 774381435#32, 1285517388#32, 251060506#32, 1847068539#32, 1324737403#32, 1849433649#32, 3456333100#32, 1849302643#32, 1849368146#32, 251716624#32]
def iStage3 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage3`
(function offsets 0x1050 to 0x108c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Stage3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iStage3 T.init).getD T.init

end AesGcmKdw256.Stage3Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage4 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1846035739#32, 1019282441#32, 251716624#32, 250929434#32, 1324671260#32, 774381435#32, 1849433649#32, 250995579#32, 1849302643#32, 1285517388#32, 1849368146#32, 3456398636#32]
def iStage4 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x0c#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage4`
(function offsets 0x108c to 0x10c4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Stage4Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iStage4 T.init).getD T.init

end AesGcmKdw256.Stage4Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage5 : List (BitVec 32) := [1036000377#32, 1847149369#32, 1310722344#32, 1848646920#32, 1019282441#32, 1035999352#32, 1846035739#32, 1285517388#32, 3456464172#32, 774381435#32, 1847068539#32, 251257114#32, 1324998940#32, 251716624#32, 1324934011#32, 1849302643#32, 1849433649#32, 1849368146#32]
def iStage5 : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage5`
(function offsets 0x10c4 to 0x110c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Stage5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iStage5 T.init).getD T.init

end AesGcmKdw256.Stage5Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage6 : List (BitVec 32) := [1310722344#32, 1035998327#32, 1847018231#32, 1019282441#32, 1848646920#32, 1846035739#32, 251126042#32, 1285517388#32, 3456529708#32, 774381435#32, 1849302643#32, 251716624#32, 251192187#32, 1324867868#32, 1849368146#32, 1849433649#32]
def iStage6 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage6`
(function offsets 0x110c to 0x114c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Stage6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iStage6 T.init).getD T.init

end AesGcmKdw256.Stage6Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wStage7 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1846035739#32, 1035997302#32, 1846952662#32, 774381435#32, 1019282441#32, 1285517388#32, 1035996277#32, 251060506#32, 1847068539#32, 1849302643#32, 3456595244#32, 1324802332#32, 1324737403#32, 251716624#32, 1849433649#32, 1849368146#32]
def iStage7 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.Stage7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage7`
(function offsets 0x114c to 0x1194) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Stage7Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iStage7 T.init).getD T.init

end AesGcmKdw256.Stage7Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TStartChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw256
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

def wTStart : List (BitVec 32) := [1846755952#32, 3405774981#32, 4043423935#32, 1019282441#32, 2907071608#32, 1847149369#32, 1320951709#32, 2906936436#32, 1846821524#32, 3456136492#32, 2907004022#32, 1846952662#32, 1847018231#32]
def iTStart : List Instr :=
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x1d#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) :: []

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TStartRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `TStart`
(function offsets 0xef8 to 0xf2c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.TStartSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

def sym : T.SSt := (T.run iTStart T.init).getD T.init

end AesGcmKdw256.TStartSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunDefs
/-! # The tail of the dec-256 kernel (`+0xef8 … +0x1248`): definitions and generic lemmas

`KS g m0 v b`: register `v` is the keystream of block `b` up to the last `EOR` with round key 10.
The GHASH of the tail: the blocks `k … N-1` (the first absorbing `acc k`) are multiplied by
`H^r … H^1`; `aL/aH/aM H n cs` are the three accumulators of a prefix `cs` of the entries when `n`
blocks remain after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- Round key 10 in the base memory. -/
def K14 (g : LG) (m0 : Memory) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 224)

/-- `v` is the keystream register of block `b` (before the `EOR` with round key 10). -/
def KS (g : LG) (m0 : Memory) (v : BitVec 128) (b : Nat) : Prop :=
  ∀ p : BitVec 128, leBytes 16 (p ^^^ (v ^^^ K14 g m0)) =
    gctr g.key (incN b (blockOfBytes g.ivb)) (leBytes 16 p)

/-- Input block `j` (bytes). -/
def inB (g : LG) (j : Nat) : List (BitVec 8) := (g.x.drop (16 * j)).take 16
/-- Output block `j` (bytes). -/
def outB (g : LG) (j : Nat) : List (BitVec 8) := (g.y.drop (16 * j)).take 16
/-- Input block `j` as a GCM block. -/
def xb (g : LG) (j : Nat) : BitVec 128 := blockOfBytes (inB g j)

/-- The entry `i` of the tail's GHASH from block `k`. -/
def ent (g : LG) (k i : Nat) : BitVec 128 := if i = 0 then g.acc k ^^^ xb g k else xb g (k + i)
/-- The first `n` entries. -/
def ents (g : LG) (k n : Nat) : List (BitVec 128) := (List.range n).map (ent g k)

/-- The twisted power `H^n` as in the table. -/
def pw (H : BitVec 128) (n : Nat) : BitVec 128 := twist (hpow H n)

def aL (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (pw H (n + cs.length + 1))) ^^^ aL H n cs
def aH (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (pw H (n + cs.length + 1))) ^^^ aH H n cs
def aM (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c) (lo (pw H (n + cs.length + 1)) ^^^ hi (pw H (n + cs.length + 1))) ^^^
      aM H n cs

/-! ## GHASH over `r` blocks -/

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunInv
/-! # The tail of the dec-256 kernel: invariants at the cascade and at the stages

`CIn k c s`: at the cascade segment `Casc c` (`c = 1 … 7`), `r = N - k ≤ 8 - c` blocks left,
the first block's input and output in `v9`/`v12`, `c - 1` keystream shifts done.
`SIn k i b s`: at stage `i` (`i = 1 … 7`; `8` is `Fin` at `+0x1194`), block `b = N - 9 + i` loaded
in `v9` with its output in `v12` (not stored), the blocks `k … b-1` hashed into `v17`/`v19`/`v18`
with the powers `H^(N-k) … H^(N-b+1)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- Text offsets of the stages (`8`: `Fin`). -/
def stOff : Nat → Nat
  | 1 => 57128
  | 2 => 57176
  | 3 => 57232
  | 4 => 57292
  | 5 => 57348
  | 6 => 57420
  | 7 => 57484
  | _ => 57556

/-- Text offsets of the cascade segments. -/
def cOff : Nat → Nat
  | 1 => 56944
  | 2 => 56992
  | 3 => 57024
  | 4 => 57052
  | 5 => 57076
  | 6 => 57100
  | _ => 57116

/-- The table registers stage `i` and the later ones use without loading them. -/
structure TabR (H : BitVec 128) (i : Nat) (s : State) : Prop where
  t8 : i ≤ 1 → s.vregs.regs 25#5 = ext8 (pw H 8) (pw H 8)
  t78 : i ≤ 2 → s.vregs.regs 24#5 = kara (pw H 8) ++ kara (pw H 7)
  t7 : i ≤ 2 → s.vregs.regs 23#5 = ext8 (pw H 7) (pw H 7)
  t6 : i ≤ 3 → s.vregs.regs 22#5 = ext8 (pw H 6) (pw H 6)
  t56 : i ≤ 4 → s.vregs.regs 21#5 = kara (pw H 6) ++ kara (pw H 5)
  t5 : i ≤ 4 → s.vregs.regs 20#5 = ext8 (pw H 5) (pw H 5)
  t34 : i = 6 → s.vregs.regs 24#5 = kara (pw H 4) ++ kara (pw H 3)
  t12 : i = 8 → s.vregs.regs 21#5 = kara (pw H 2) ++ kara (pw H 1)

structure SIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k i b : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (stOff i)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  hb : b + 9 = g.N + i
  hkb : k ≤ b
  hk8 : g.N ≤ k + 8
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (b + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * b)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → s.regs.regs r = g.r0 r
  v9 : leBytes 16 (s.vregs.regs 9#5) = inB g b
  v12 : leBytes 16 (s.vregs.regs 12#5) = outB g b
  v16 : s.vregs.regs 16#5 = if b = k then swap64 (g.acc k) else 0
  v29 : s.vregs.regs 29#5 = K14 g m0
  ks : ∀ j, i ≤ j → j < 8 → KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (b + 1 + (j - i))
  a17 : 2 ≤ i → s.vregs.regs 17#5 = aL g.H (9 - i) (ents g k (b - k))
  a19 : 2 ≤ i → s.vregs.regs 19#5 = aH g.H (9 - i) (ents g k (b - k))
  a18 : 2 ≤ i → s.vregs.regs 18#5 = aM g.H (9 - i) (ents g k (b - k))
  tab : TabR g.H i s
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 g.N
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem b

structure CIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k c : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (cOff c)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  hr : g.N + c ≤ k + 8
  hk : k < g.N
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  x5 : s.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k))
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → s.regs.regs r = g.r0 r
  v9 : leBytes 16 (s.vregs.regs 9#5) = inB g k
  v12 : leBytes 16 (s.vregs.regs 12#5) = outB g k
  v16 : s.vregs.regs 16#5 = swap64 (g.acc k)
  v29 : s.vregs.regs 29#5 = K14 g m0
  ks1 : k + 1 < g.N → KS g m0 (s.vregs.regs 1#5) (k + 1)
  ks : ∀ j, c ≤ j → j < 8 → k + j + 1 < g.N + c →
    KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + j + 1 - c)
  z : 2 ≤ c → s.vregs.regs 17#5 = 0 ∧ s.vregs.regs 18#5 = 0 ∧ s.vregs.regs 19#5 = 0
  t8 : s.vregs.regs 25#5 = ext8 (pw g.H 8) (pw g.H 8)
  t7 : s.vregs.regs 23#5 = ext8 (pw g.H 7) (pw g.H 7)
  t6 : s.vregs.regs 22#5 = ext8 (pw g.H 6) (pw g.H 6)
  t5 : s.vregs.regs 20#5 = ext8 (pw g.H 5) (pw g.H 5)
  t56 : s.vregs.regs 21#5 = kara (pw g.H 6) ++ kara (pw g.H 5)
  t24 : s.vregs.regs 24#5 =
    if c ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7) else kara (pw g.H 4) ++ kara (pw g.H 3)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 9 - c)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k

end AesGcmKdw256
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wStage1 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1846036242#32, 251257107#32, 1846035739#32, 251716624#32, 1019282441#32, 774381435#32, 1324998929#32, 1285517388#32, 3456202028#32, 250798962#32]
def iStage1 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage1`
(function offsets 0xcd0 to 0xd00) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Stage1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iStage1 T.init).getD T.init

end AesGcmKdw.Stage1Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wStage2 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1846035739#32, 774381435#32, 251126042#32, 1019282441#32, 251716624#32, 251192187#32, 1285517388#32, 1324867868#32, 1849302643#32, 1849433649#32, 1849368146#32, 3456267564#32]
def iStage2 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x0c#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage2`
(function offsets 0xd00 to 0xd38) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Stage2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iStage2 T.init).getD T.init

end AesGcmKdw.Stage2Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wStage3 : List (BitVec 32) := [1310722344#32, 1019282441#32, 1285517388#32, 1848646920#32, 1846035739#32, 3456333100#32, 774381435#32, 1847068539#32, 251060506#32, 251716624#32, 1324737403#32, 1324802332#32, 1849302643#32, 1849368146#32, 1849433649#32]
def iStage3 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage3`
(function offsets 0xd38 to 0xd74) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Stage3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iStage3 T.init).getD T.init

end AesGcmKdw.Stage3Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wStage4 : List (BitVec 32) := [1310722344#32, 1848646920#32, 1019282441#32, 1846035739#32, 251716624#32, 1324671260#32, 250929434#32, 1849433649#32, 1285517388#32, 774381435#32, 3456398636#32, 1849302643#32, 250995579#32, 1849368146#32]
def iStage4 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage4`
(function offsets 0xd74 to 0xdac) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Stage4Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iStage4 T.init).getD T.init

end AesGcmKdw.Stage4Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wStage5 : List (BitVec 32) := [1285517388#32, 1310722344#32, 1848646920#32, 1846035739#32, 1036000377#32, 1847149369#32, 1035999352#32, 774381435#32, 1019282441#32, 1847068539#32, 251257114#32, 1324998940#32, 251716624#32, 3456464172#32, 1849302643#32, 1324934011#32, 1849433649#32, 1849368146#32]
def iStage5 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage5`
(function offsets 0xdac to 0xdf4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Stage5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iStage5 T.init).getD T.init

end AesGcmKdw.Stage5Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wStage6 : List (BitVec 32) := [1310722344#32, 1285517388#32, 1848646920#32, 1035998327#32, 1847018231#32, 251716624#32, 1846035739#32, 774381435#32, 251126042#32, 1324867868#32, 251192187#32, 1019282441#32, 1849368146#32, 1849302643#32, 3456529708#32, 1849433649#32]
def iStage6 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage6`
(function offsets 0xdf4 to 0xe34) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Stage6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iStage6 T.init).getD T.init

end AesGcmKdw.Stage6Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wStage7 : List (BitVec 32) := [1285517388#32, 1310722344#32, 1035997302#32, 1846952662#32, 1848646920#32, 251716624#32, 1846035739#32, 1019282441#32, 1324802332#32, 774381435#32, 1849433649#32, 1035996277#32, 1847068539#32, 3456595244#32, 251060506#32, 1324737403#32, 1849302643#32, 1849368146#32]
def iStage7 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Stage7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage7`
(function offsets 0xe34 to 0xe7c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.Stage7Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iStage7 T.init).getD T.init

end AesGcmKdw.Stage7Seg
end

section
-- module Solutions.AesGcmDebianAllKdecC.TStartChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

def wTStart : List (BitVec 32) := [1320886141#32, 3405774981#32, 4043423935#32, 2907071608#32, 1847149369#32, 1019282441#32, 2906936436#32, 1846821524#32, 1846755952#32, 2907004022#32, 1846952662#32, 1847018231#32, 3456136492#32]
def iTStart : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1b#5 0x03#5 0x1b#5 0x1d#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x09#5 0x0c#5) :: []

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.TStartRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `TStart`
(function offsets 0xbe0 to 0xc14) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.TStartSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

def sym : T.SSt := (T.run iTStart T.init).getD T.init

end AesGcmKdw.TStartSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.TRunDefs
/-! # The tail of the dec-128 kernel (`+0xbe0 … +0xf28`): definitions and generic lemmas

`KS g m0 v b`: register `v` is the keystream of block `b` up to the last `EOR` with round key 10.
The GHASH of the tail: the blocks `k … N-1` (the first absorbing `acc k`) are multiplied by
`H^r … H^1`; `aL/aH/aM H n cs` are the three accumulators of a prefix `cs` of the entries when `n`
blocks remain after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- Round key 10 in the base memory. -/
def K10 (g : LG) (m0 : Memory) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 160)

/-- `v` is the keystream register of block `b` (before the `EOR` with round key 10). -/
def KS (g : LG) (m0 : Memory) (v : BitVec 128) (b : Nat) : Prop :=
  ∀ p : BitVec 128, leBytes 16 (p ^^^ (v ^^^ K10 g m0)) =
    gctr g.key (incN b (blockOfBytes g.ivb)) (leBytes 16 p)

/-- Input block `j` (bytes). -/
def inB (g : LG) (j : Nat) : List (BitVec 8) := (g.x.drop (16 * j)).take 16
/-- Output block `j` (bytes). -/
def outB (g : LG) (j : Nat) : List (BitVec 8) := (g.y.drop (16 * j)).take 16
/-- Input block `j` as a GCM block. -/
def xb (g : LG) (j : Nat) : BitVec 128 := blockOfBytes (inB g j)

/-- The entry `i` of the tail's GHASH from block `k`. -/
def ent (g : LG) (k i : Nat) : BitVec 128 := if i = 0 then g.acc k ^^^ xb g k else xb g (k + i)
/-- The first `n` entries. -/
def ents (g : LG) (k n : Nat) : List (BitVec 128) := (List.range n).map (ent g k)

/-- The twisted power `H^n` as in the table. -/
def pw (H : BitVec 128) (n : Nat) : BitVec 128 := twist (hpow H n)

def aL (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (pw H (n + cs.length + 1))) ^^^ aL H n cs
def aH (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (pw H (n + cs.length + 1))) ^^^ aH H n cs
def aM (H : BitVec 128) (n : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c) (lo (pw H (n + cs.length + 1)) ^^^ hi (pw H (n + cs.length + 1))) ^^^
      aM H n cs

/-! ## GHASH over `r` blocks -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.TRunInv
/-! # The tail of the dec-128 kernel: invariants at the cascade and at the stages

`CIn k c s`: at the cascade segment `Casc c` (`c = 1 … 7`), `r = N - k ≤ 8 - c` blocks left,
the first block's input and output in `v9`/`v12`, `c - 1` keystream shifts done.
`SIn k i b s`: at stage `i` (`i = 1 … 7`; `8` is `Fin` at `+0xe7c`), block `b = N - 9 + i` loaded
in `v9` with its output in `v12` (not stored), the blocks `k … b-1` hashed into `v17`/`v19`/`v18`
with the powers `H^(N-k) … H^(N-b+1)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- Text offsets of the stages (`8`: `Fin`). -/
def stOff : Nat → Nat
  | 1 => 39088
  | 2 => 39136
  | 3 => 39192
  | 4 => 39252
  | 5 => 39308
  | 6 => 39380
  | 7 => 39444
  | _ => 39516

/-- Text offsets of the cascade segments. -/
def cOff : Nat → Nat
  | 1 => 38904
  | 2 => 38952
  | 3 => 38984
  | 4 => 39012
  | 5 => 39036
  | 6 => 39060
  | _ => 39076

/-- The table registers stage `i` and the later ones use without loading them. -/
structure TabR (H : BitVec 128) (i : Nat) (s : State) : Prop where
  t8 : i ≤ 1 → s.vregs.regs 25#5 = ext8 (pw H 8) (pw H 8)
  t78 : i ≤ 2 → s.vregs.regs 24#5 = kara (pw H 8) ++ kara (pw H 7)
  t7 : i ≤ 2 → s.vregs.regs 23#5 = ext8 (pw H 7) (pw H 7)
  t6 : i ≤ 3 → s.vregs.regs 22#5 = ext8 (pw H 6) (pw H 6)
  t56 : i ≤ 4 → s.vregs.regs 21#5 = kara (pw H 6) ++ kara (pw H 5)
  t5 : i ≤ 4 → s.vregs.regs 20#5 = ext8 (pw H 5) (pw H 5)
  t34 : i = 6 → s.vregs.regs 24#5 = kara (pw H 4) ++ kara (pw H 3)
  t12 : i = 8 → s.vregs.regs 21#5 = kara (pw H 2) ++ kara (pw H 1)

structure SIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k i b : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (stOff i)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  hb : b + 9 = g.N + i
  hkb : k ≤ b
  hk8 : g.N ≤ k + 8
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (b + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * b)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → s.regs.regs r = g.r0 r
  v9 : leBytes 16 (s.vregs.regs 9#5) = inB g b
  v12 : leBytes 16 (s.vregs.regs 12#5) = outB g b
  v16 : s.vregs.regs 16#5 = if b = k then swap64 (g.acc k) else 0
  v29 : s.vregs.regs 29#5 = K10 g m0
  ks : ∀ j, i ≤ j → j < 8 → KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (b + 1 + (j - i))
  a17 : 2 ≤ i → s.vregs.regs 17#5 = aL g.H (9 - i) (ents g k (b - k))
  a19 : 2 ≤ i → s.vregs.regs 19#5 = aH g.H (9 - i) (ents g k (b - k))
  a18 : 2 ≤ i → s.vregs.regs 18#5 = aM g.H (9 - i) (ents g k (b - k))
  tab : TabR g.H i s
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 g.N
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem b

structure CIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k c : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (cOff c)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  hr : g.N + c ≤ k + 8
  hk : k < g.N
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  x5 : s.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k))
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → s.regs.regs r = g.r0 r
  v9 : leBytes 16 (s.vregs.regs 9#5) = inB g k
  v12 : leBytes 16 (s.vregs.regs 12#5) = outB g k
  v16 : s.vregs.regs 16#5 = swap64 (g.acc k)
  v29 : s.vregs.regs 29#5 = K10 g m0
  ks1 : k + 1 < g.N → KS g m0 (s.vregs.regs 1#5) (k + 1)
  ks : ∀ j, c ≤ j → j < 8 → k + j + 1 < g.N + c →
    KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + j + 1 - c)
  z : 2 ≤ c → s.vregs.regs 17#5 = 0 ∧ s.vregs.regs 18#5 = 0 ∧ s.vregs.regs 19#5 = 0
  t8 : s.vregs.regs 25#5 = ext8 (pw g.H 8) (pw g.H 8)
  t7 : s.vregs.regs 23#5 = ext8 (pw g.H 7) (pw g.H 7)
  t6 : s.vregs.regs 22#5 = ext8 (pw g.H 6) (pw g.H 6)
  t5 : s.vregs.regs 20#5 = ext8 (pw g.H 5) (pw g.H 5)
  t56 : s.vregs.regs 21#5 = kara (pw g.H 6) ++ kara (pw g.H 5)
  t24 : s.vregs.regs 24#5 =
    if c ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7) else kara (pw g.H 4) ++ kara (pw g.H 3)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 9 - c)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k

end AesGcmKdw
end


